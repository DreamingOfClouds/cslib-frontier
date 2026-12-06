/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card

/-!
# Binary output summaries

A write-only binary output has three observations for acceptance by exactly `[true]`: empty,
accepting, and other. A summary suffices to update this observation when the machine emits a bit.

## Main definitions

* `Turing.OutputSummary.ofList`, `Turing.OutputSummary.toList`: summarize an output and choose its
  canonical word.
* `Turing.OutputSummary.append`: update the summary after an optional emission.
-/

@[expose] public section

namespace Turing

/-- Three-value summary of the write-only binary output tape sufficient to determine `[true]`
acceptance: empty (`[]`), exactly `[true]`, or any other word. -/
inductive OutputSummary where
  /-- Empty output `[]`. -/
  | empty
  /-- Exactly the accepting output `[true]`. -/
  | accept
  /-- Any output other than `[]` and `[true]`. -/
  | other
  deriving DecidableEq, Repr

namespace OutputSummary

instance : Fintype OutputSummary where
  elems := {.empty, .accept, .other}
  complete x := by cases x <;> simp

@[simp]
lemma card : Fintype.card OutputSummary = 3 := rfl

/-- Summarize a binary output word. -/
def ofList (w : List Bool) : OutputSummary :=
  if w = [] then .empty else if w = [true] then .accept else .other

@[simp]
lemma ofList_true : ofList [true] = .accept := rfl

@[simp]
lemma ofList_false : ofList [false] = .other := rfl

/-- A canonical representative word realizing a given `OutputSummary`. -/
def toList : OutputSummary → List Bool
  | .empty => []
  | .accept => [true]
  | .other => [false]

attribute [simp] toList.eq_1 toList.eq_2 toList.eq_3

@[simp]
lemma ofList_toList (o : OutputSummary) : ofList o.toList = o := by
  cases o <;> rfl

@[simp]
lemma ofList_nil : ofList [] = .empty := rfl

lemma ofList_eq_accept_iff {w : List Bool} : ofList w = .accept ↔ w = [true] := by
  unfold ofList
  split_ifs <;> simp_all

/-- The representative word is empty, a singleton true, or a singleton false. -/
@[simp]
lemma toList_ofList (w : List Bool) :
    (ofList w).toList = if w = [] then [] else if w = [true] then [true] else [false] := by
  unfold ofList
  split_ifs <;> rfl

/-- Update an output summary when appending an optional output bit. -/
def append (o : OutputSummary) : Option Bool → OutputSummary
  | none => o
  | some true => match o with
    | .empty => .accept
    | .accept => .other
    | .other => .other
  | some false => .other

/-- `ofList` is a homomorphism with respect to appending an optional output bit. -/
lemma ofList_append (w : List Bool) (sym : Option Bool) :
    ofList (w ++ sym.toList) = (ofList w).append sym := by
  rcases sym with _ | b
  · simp [append]
  · rcases w with _ | ⟨a, rest⟩
    · cases b <;> rfl
    · cases a <;> cases rest <;> cases b <;> rfl

/-- Encode empty output as zero, the accepting output as one, and all other outputs as two. -/
@[simps apply]
def equivFin : OutputSummary ≃ Fin 3 where
  toFun
    | .empty => ⟨0, by decide⟩
    | .accept => ⟨1, by decide⟩
    | .other => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .other
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | lia

end OutputSummary

end Turing
