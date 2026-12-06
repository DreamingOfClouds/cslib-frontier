/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Syntax
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Recursive Word-RAM execution

A procedure chooses the registers saved across its calls. The callee receives the prepared
registers and the current heap. Its caller resumes with the saved registers restored and the
callee's heap. Client loads and stores use addresses below the stack base. The two indices on
an evaluation bound source work and count the greatest number of simultaneously saved frames.

## Main definitions

* `restore` takes the selected registers from the caller and all other registers and memory
  from the callee.
* `Body.Eval` gives the source execution rules, indexed by a work budget and maximum depth.

## Main results

* `restore_saved`, `restore_other` and `restore_mem` give the register and memory values
  available to a continuation.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {k r : ℕ}

/-- Restore the caller's saved bank and keep the callee's other registers and memory. -/
noncomputable def restore (saved : Fin k ↪ Fin r) (parent child : Data r) : Data r where
  regs := Function.extend saved (parent.regs ∘ saved) child.regs
  mem := child.mem

@[simp] theorem restore_saved (saved : Fin k ↪ Fin r) (parent child : Data r) (i : Fin k) :
    (restore saved parent child).regs (saved i) = parent.regs (saved i) :=
  saved.injective.extend_apply _ _ _

@[simp] theorem restore_other (saved : Fin k ↪ Fin r) (parent child : Data r) {j : Fin r}
    (hj : ∀ i, saved i ≠ j) : (restore saved parent child).regs j = child.regs j :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hj i hi)

@[simp] theorem restore_mem (saved : Fin k ↪ Fin r) (parent child : Data r) :
    (restore saved parent child).mem = child.mem := by rfl

/-- Evaluation of a procedure body. A tail call restarts the entry with the current registers.
An ordinary call saves the caller's registers *before* preparing the child's arguments. Work
adds across siblings, while the depth takes their maximum. Every ordinary RAM fragment is
charged by its frontier-bounded native execution. -/
inductive Body.Eval (w base : ℕ) (saved : Fin k ↪ Fin r) (root : Body r) :
    Body r → Data r → Data r → ℕ → ℕ → Prop where
  | ret {x : Data r} : Eval w base saved root .ret x x 1 0
  | tail {x y : Data r} {t h : ℕ} : Eval w base saved root root x y t h →
      Eval w base saved root .tail x y (t + 1) h
  | exec {x y : Data r} {a : ℕ} {next : Body r} {z : Data r} {t h : ℕ}
      {code : Code .standard r} : ExecBounded w base code x y a →
      Eval w base saved root next y z t h →
      Eval w base saved root (.exec code next) x z (a + t) h
  | branch_pos {cond : Cond r} {x y : Data r} {yes no : Body r} {t h : ℕ} :
       cond.Holds x → Eval w base saved root yes x y t h →
      Eval w base saved root (.branch cond yes no) x y (t + 1) h
  | branch_neg {cond : Cond r} {x y : Data r} {yes no : Body r} {t h : ℕ} :
       ¬cond.Holds x → Eval w base saved root no x y t h →
      Eval w base saved root (.branch cond yes no) x y (t + 1) h
  | call {prepare : Code .standard r} {x a : Data r} {p : ℕ} {b : Data r} {t₁ h₁ : ℕ}
      {resume : Body r} {z : Data r} {t₂ h₂ : ℕ} :
      ExecBounded w base prepare x a p → Eval w base saved root root a b t₁ h₁ →
      Eval w base saved root resume (restore saved x b) z t₂ h₂ →
      Eval w base saved root (.call prepare resume) x z (p + t₁ + t₂ + 1) (max (h₁ + 1) h₂)

end Cslib.WordRAM.Procedure
