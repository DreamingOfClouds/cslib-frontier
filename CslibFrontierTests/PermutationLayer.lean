/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

import CslibFrontier.Computability.Circuit.NNF.PermutationLayer

/-!
# Boundary cases for the permutation layer

The zero-dimensional square has one model. Hitting all rows alone is insufficient.
-/

set_option linter.privateModule false

open Cslib

example : ((Finset.univ : Finset (Finset (Fin 0 × Fin 0))).filter (fun s =>
    s.card = 0 ∧ (∀ i, ∃ j, (i, j) ∈ s) ∧ (∀ j, ∃ i, (i, j) ∈ s))).card = 1 := by
  simpa using (card_minZeroSupports (ι := Fin 0))

private def oneColumn : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}

example : (∀ i : Fin 2, ∃ j : Fin 2, (i, j) ∈ oneColumn) ∧
    ¬ ∃ π : Equiv.Perm (Fin 2), ∀ i j, (i, j) ∈ oneColumn ↔ π i = j := by
  constructor
  · decide
  · intro h
    have hc := ((zeroSupport_eq_permGraph_iff oneColumn (by decide)).mp h).2 1
    exact (by decide : ¬ ∃ i : Fin 2, (i, 1) ∈ oneColumn) hc
