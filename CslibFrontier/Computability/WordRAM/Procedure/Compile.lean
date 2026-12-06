/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Dispatch
public import CslibFrontier.Computability.WordRAM.Procedure.Runtime
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Compiling recursive Word-RAM procedures

The compiled controller repeatedly executes the block selected by its phase register. A source
call saves its generated continuation label and its live register bank. A tail call goes
directly to the entry. The code and register count depend only on the source procedure.

The proof of `Body.Eval.executes` follows the source evaluation, including both the child and the
resumption of a non-tail call. Source fragments may read and write the heap below the runtime
stack base. A fitting endpoint for the deepest live frame suffices for every push and pop.

## Main definitions

* `Body.compile` lowers a procedure to structured, recursion-free RAM code.
* `Body.overhead` bounds the native instructions per unit of source work in terms of the number
  of blocks and saved registers.

## Main results

* `Body.Eval.execWithin` runs the compiled code within its instruction budget and recovers the
  source registers and heap below the stack base.
* `Body.Eval.executes` gives the flat program's result and counts its final halt.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {r k w base cap : ℕ} {root : Body r} {saved : Fin k ↪ Fin r}

/-- One uniform upper bound for the dispatch, spill or restore, and loop overhead of a source
control operation. Its two variable terms count table entries and saved registers. -/
@[expose] def Body.overhead (k : ℕ) (root : Body r) : ℕ :=
  3 * root.blocks.length + 2 * (k + 1) + 8

/-- Enter a recursive procedure. The designated input register holds its runtime stack base. -/
@[expose] def Body.compile (saved : Fin k ↪ Fin r) (stackBase : Fin r) (root : Body r) :
    Code .standard (r + 8) :=
  .seq (setup k stackBase) (Body.loop saved root)

-- A block finishes the current iteration before the dispatcher runs its remaining iterations.
private def Follow (loop code : Code .standard r) (x : Data r) (post : Data r → Prop)
    (budget : ℕ) : Prop :=
  ∃ m z a b, ExecWithin w code x m a ∧ ExecWithin w loop m z b ∧ post z ∧ a + b ≤ budget

private theorem Follow.prefix {loop pre code : Code .standard r} {x y : Data r} {post A B}
    (hpre : ExecWithin w pre x y A) (h : Follow (w := w) loop code y post B) :
    Follow (w := w) loop (.seq pre code) x post (A + B) := by
  obtain ⟨m, z, a, b, hc, hl, hz, hab⟩ := h
  exact ⟨m, z, _, b, hpre.seq hc, hl, hz, by lia⟩

private theorem Follow.mono {loop code : Code .standard r} {u post A B}
    (h : Follow (w := w) loop code u post A) (hab : A ≤ B) :
    Follow (w := w) loop code u post B := by
  obtain ⟨m, z, a, b, hc, hl, hz, ht⟩ := h
  exact ⟨m, z, a, b, hc, hl, hz, ht.trans hab⟩

-- The selected block may start on data with the dispatcher's comparison scratch updated.
private theorem enterLoop {b : Block r} {i : ℕ} {s : List (Frame k)} {x u post T}
    (hl : root.blocks[i]? = some b) (hfit : Fits w root.blocks.length)
    (hu : Ready base s x u) (hp : u.regs phaseReg = i + 1)
    (h : ∀ v, Ready base s x v →
      Follow (w := w) (Body.loop saved root) (b.emit saved) v post T) :
    ∃ z, ExecWithin w (Body.loop saved root) u z (3 * root.blocks.length + 2 + T) ∧ post z := by
  obtain ⟨m, z, a, b', hc, hloop, hz, hab⟩ := h _ (hu.setTest (i + 1))
  have hgo : (Cond.lt zeroReg phaseReg).Holds u := by
    change u.regs zeroReg < u.regs phaseReg
    rw [hu.zero_eq, hp]
    lia
  have hi := (List.getElem?_eq_some_iff.mp hl).choose
  have hd := execWithin_dispatch (saved := saved) hl hp (hfit.of_le hi) hc
  exact ⟨z, (ExecWithin.loop_iter hgo hd hloop).mono (by lia), hz⟩

private theorem follow_eval {src : Body r} {x y : Data r} {work depth : ℕ}
    (he : Body.Eval w base saved root src x y work depth)
    (hlabels : Fits w root.blocks.length) (hroom : Fits w (base + cap * (k + 1))) :
    ∀ {block}, Body.Lowered root.blocks src block → ∀ {s : List (Frame k)} {u post credit},
      Ready base s x u → s.length + depth ≤ cap →
      (∀ v, Ready base s y v → Follow (w := w) (Body.loop saved root)
        (Block.ret.emit saved) v post (root.overhead k + credit)) →
      Follow (w := w) (Body.loop saved root) (block.emit saved) u post
        (root.overhead k * work + credit) := by
  obtain ⟨entry, hentry, hroot⟩ := root.lowered_blocks
  have hpos : 0 < root.overhead k := by simp [Body.overhead]
  have h1 : Fits w 1 := hlabels.of_le (by simp [Body.blocks])
  induction he with
  | ret =>
    rintro _ ⟨⟩ _ u post credit hu _ done
    simpa using done u hu
  | tail _ ih =>
    rintro _ ⟨⟩ s u post credit hu hcap done
    obtain ⟨z, hz, hpost⟩ := enterLoop hentry hlabels (hu.setPhase 1) (Data.set_regs_self ..)
      (fun v hv => ih hroot hv hcap done)
    refine ⟨_, z, 1, _, ExecWithin.const h1, hz, hpost, ?_⟩
    simp only [Nat.mul_add, Nat.mul_one, Body.overhead]
    lia
  | @exec x y a next z t h code hc _ ih =>
    rintro _ ⟨⟩ s u post credit hu hcap done
    rename_i hb
    obtain ⟨v, hv, hr⟩ := hu.exec hc
    exact ((ih hb hr hcap done).prefix hv).mono (by
      rw [Nat.mul_add]
      have := Nat.le_mul_of_pos_left a hpos
      lia)
  | branch_pos hcond _ ih =>
    rintro _ ⟨⟩ s u post credit hu hcap done
    rename_i hy hn
    obtain ⟨m, z, a, b, run, rest, hz, ht⟩ := ih hy hu hcap done
    refine ⟨m, z, _, b, ExecWithin.branch_pos ((hu.holds_iff _).2 hcond) run, rest, hz, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    lia
  | branch_neg hcond _ ih =>
    rintro _ ⟨⟩ s u post credit hu hcap done
    rename_i hy hn
    obtain ⟨m, z, a, b, run, rest, hz, ht⟩ := ih hn hu hcap done
    refine ⟨m, z, _, b, ExecWithin.branch_neg (fun h => hcond ((hu.holds_iff _).1 h)) run,
      rest, hz, ?_⟩
    simp only [Nat.mul_add, Nat.mul_one, Body.overhead] at *
    lia
  | @call prepare x a p b t₁ h₁ resume z t₂ h₂ prep _ _ child cont =>
    rintro _ ⟨⟩ s u post credit hu hcap done
    rename_i lookup lowered
    obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.mp lookup
    have hslot : s.length + 1 ≤ cap := by lia
    have hfits := hroom.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right (k + 1) hslot) base)
    obtain ⟨v, push, hv⟩ := hu.push saved _ (hlabels.of_le hil) hfits
    obtain ⟨v', args, hv'⟩ := hv.exec prep
    have hdesc : (s.length + 1) + h₁ ≤ cap := by lia
    have hresume : s.length + h₂ ≤ cap := by lia
    obtain ⟨out, rest, hout⟩ := enterLoop hentry hlabels (hv'.setPhase 1) (Data.set_regs_self ..)
      (post := post) (T := root.overhead k * t₁ + (root.overhead k * t₂ + credit)) (by
        intro start hs
        apply child hroot hs (by simpa using hdesc)
        intro ret hr
        obtain ⟨back, pop, hback, phase⟩ := hr.pop saved hfits
        obtain ⟨endState, rest, hend⟩ := enterLoop lookup hlabels hback phase
          (fun _ h => cont lowered h hresume done)
        have hne : ¬(Cond.eq topReg zeroReg).Holds ret := by
          change ret.regs topReg ≠ ret.regs zeroReg
          rw [hr.top_eq, hr.zero_eq, List.length_cons]
          lia
        exact ⟨back, endState, _, _, ExecWithin.branch_neg hne pop, rest, hend, by
          simp only [Body.overhead]; lia⟩)
    refine ⟨_, out, _, _, push.seq (args.seq (ExecWithin.const h1)), rest, hout, ?_⟩
    have hpay := Nat.le_mul_of_pos_left p hpos
    simp only [Nat.mul_add, Nat.mul_one, Body.overhead] at *
    lia

/-- The compiled code returns every client register and the final heap below the stack base.
Initialization and the first dispatch are charged once. The stack starts and ends empty in
arbitrary memory; its base is read from a client register. -/
theorem Body.Eval.execWithin {x : Data (r + 8)} {y : Data r} {work depth : ℕ}
    (stackBase : Fin r)
    (he : Body.Eval w (x.regs (userReg stackBase)) saved root root (x.comap userReg) y work depth)
    (hwidth : Fits w (k + 1)) (hlabels : Fits w root.blocks.length)
    (hroom : Fits w (x.regs (userReg stackBase) + depth * (k + 1))) :
    ∃ z, ExecWithin w (root.compile saved stackBase) x z
        (root.overhead k * work + 3 * root.blocks.length + 8) ∧
      Ready (x.regs (userReg stackBase)) ([] : List (Frame k)) y z := by
  obtain ⟨entry, hentry, hl⟩ := root.lowered_blocks
  obtain ⟨u, init, hu, hp⟩ := initialize_exec k stackBase x hwidth
  obtain ⟨z, run, hz⟩ := enterLoop hentry hlabels hu hp
    (post := Ready (x.regs (userReg stackBase)) ([] : List (Frame k)) y)
    (T := root.overhead k * work + 0) (by
      intro start hs
      apply follow_eval he hlabels hroom hl hs (by simp)
      intro v hv
      have hh : (Cond.eq topReg zeroReg).Holds v := by
        change v.regs topReg = v.regs zeroReg
        rw [hv.top_eq, hv.zero_eq, List.length_nil]
      have hstop : ¬(Cond.lt zeroReg phaseReg).Holds (v.set phaseReg 0) := by
        change ¬(v.set phaseReg 0).regs zeroReg < (v.set phaseReg 0).regs phaseReg
        rw [(hv.setPhase 0).zero_eq, Data.set_regs_self]
        lia
      exact ⟨_, _, _, _, ExecWithin.branch_pos hh (ExecWithin.const (fits_zero w)),
        ExecWithin.loop_exit hstop, hv.setPhase 0, by simp [Body.overhead]⟩)
  exact ⟨z, (init.seq run).mono (by lia), hz⟩

/-- Append a halt reading the designated result register, paying one further instruction. -/
theorem Body.Eval.executes {x : Data (r + 8)} {y : Data r} {work depth : ℕ}
    (stackBase out : Fin r)
    (he : Body.Eval w (x.regs (userReg stackBase)) saved root root (x.comap userReg) y work depth)
    (hwidth : Fits w (k + 1)) (hlabels : Fits w root.blocks.length)
    (hroom : Fits w (x.regs (userReg stackBase) + depth * (k + 1))) :
    ∃ n ≤ root.overhead k * work + 3 * root.blocks.length + 9,
      Executes w ((root.compile saved stackBase).program (userReg out)) ⟨0, x⟩ (y.regs out) n := by
  obtain ⟨z, ⟨n, hn, run⟩, hz⟩ := he.execWithin stackBase hwidth hlabels hroom
  exact ⟨n + 1, by lia, hz.regs out ▸ run.executes (userReg out)⟩

end Cslib.WordRAM.Procedure
