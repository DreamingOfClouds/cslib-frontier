/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The permutation layer of a row-column DNF

View a Boolean matrix through its set of zero entries. Meeting every row and column
means that the matrix falsifies the DNF of all-one rows and columns. At the minimum
possible zero count these supports are exactly permutation graphs.
This is the combinatorial step in §2 of [vanBremenPote2026], not the d-D size bound.
-/

public section

namespace Cslib

/-- A zero set of cardinality equal to the side length meets every row and column
exactly when it is the graph of a permutation. The statement includes the empty square. -/
theorem zeroSupport_eq_permGraph_iff {ι : Type*} [Fintype ι]
    (s : Finset (ι × ι)) (hs : s.card = Fintype.card ι) :
    (∃ π : Equiv.Perm ι, ∀ i j, (i, j) ∈ s ↔ π i = j) ↔
      (∀ i, ∃ j, (i, j) ∈ s) ∧ (∀ j, ∃ i, (i, j) ∈ s) := by
  classical
  constructor
  · rintro ⟨π, h⟩
    exact ⟨fun i => ⟨π i, (h _ _).2 rfl⟩,
      fun j => ⟨π.symm j, (h _ _).2 (π.apply_symm_apply j)⟩⟩
  · rintro ⟨hr, hc⟩
    have card : Fintype.card ↥s = Fintype.card ι := by simpa using hs
    let row : ↥s → ι := fun a => a.val.1
    let col : ↥s → ι := fun a => a.val.2
    have br : Function.Bijective row := (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun i => by obtain ⟨j, h⟩ := hr i; exact ⟨⟨(i, j), h⟩, rfl⟩, card⟩
    have bc : Function.Bijective col := (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun j => by obtain ⟨i, h⟩ := hc j; exact ⟨⟨(i, j), h⟩, rfl⟩, card⟩
    let r := Equiv.ofBijective row br
    let c := Equiv.ofBijective col bc
    refine ⟨r.symm.trans c, fun i j => ?_⟩
    constructor
    · intro h
      let a : ↥s := ⟨(i, j), h⟩
      change c (r.symm (r a)) = j
      rw [r.symm_apply_apply]
      rfl
    · intro h
      have ha := (r.symm i).property
      have he : (r.symm i).val = (i, j) :=
        Prod.ext (r.apply_symm_apply i) h
      rwa [he] at ha

/-- Summing the weights of all minimum-zero supports of the complemented row-column DNF
gives the permutation expansion of the permanent. In particular the coefficients are one,
and setting all weights to one counts each extremal model exactly once. -/
theorem sum_minZeroSupports_eq_permanent {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (w : ι → ι → R) :
    (∑ s ∈ (Finset.univ : Finset (Finset (ι × ι))).filter (fun s =>
        s.card = Fintype.card ι ∧ (∀ i, ∃ j, (i, j) ∈ s) ∧ (∀ j, ∃ i, (i, j) ∈ s)),
      ∏ p ∈ s, w p.1 p.2) = ∑ π : Equiv.Perm ι, ∏ i, w i (π i) := by
  classical
  let emb (π : Equiv.Perm ι) : ι ↪ (ι × ι) := ⟨fun i => (i, π i), fun _ _ h => congrArg Prod.fst h⟩
  let graph (π : Equiv.Perm ι) := Finset.univ.map (emb π)
  have mem_graph (π : Equiv.Perm ι) (i j : ι) : (i, j) ∈ graph π ↔ π i = j := by
    change (i, j) ∈ Finset.univ.map (emb π) ↔ _
    constructor
    · intro h
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
      change (a, π a) = (i, j) at ha
      cases ha
      rfl
    · rintro rfl
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  symm
  apply Finset.sum_bij (fun π _ => graph π)
  · intro π _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [graph]
    · exact (zeroSupport_eq_permGraph_iff _ (by simp [graph])).mp ⟨π, mem_graph π⟩
  · intro π _ σ _ eq
    ext i
    exact (mem_graph π i (σ i)).mp (eq ▸ (mem_graph σ i (σ i)).mpr rfl)
  · intro s hs
    obtain ⟨_, hcard, hrowcol⟩ := Finset.mem_filter.mp hs
    obtain ⟨π, hπ⟩ := (zeroSupport_eq_permGraph_iff s hcard).mpr hrowcol
    exact ⟨π, Finset.mem_univ _, Finset.ext fun ⟨i, j⟩ => (mem_graph π i j).trans (hπ i j).symm⟩
  · intro π _
    simp only [graph, Finset.prod_map]
    rfl

/-- The extremal layer contains exactly one support for each permutation. -/
theorem card_minZeroSupports {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((Finset.univ : Finset (Finset (ι × ι))).filter (fun s =>
      s.card = Fintype.card ι ∧ (∀ i, ∃ j, (i, j) ∈ s) ∧
        (∀ j, ∃ i, (i, j) ∈ s))).card = (Fintype.card ι).factorial := by
  simpa [Fintype.card_perm] using
    (sum_minZeroSupports_eq_permanent (ι := ι) (fun _ _ => (1 : ℕ)))

end Cslib
