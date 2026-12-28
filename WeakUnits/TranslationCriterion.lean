module
public import WeakUnits.TranslationSpans
public import WeakUnits.IntrinsicChoice

@[expose] public section

variable {width : Nat}

/-! # The weak-unit criterion with explicit strict functors out of both product towers -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

def translationTest (h : d < width) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y, (leftSpan h t y).Equivalence) ∧ ∀ y, (rightSpan h t y).Equivalence

theorem translation_iff [UpToFour width] (r : Cellular U) (g : ClosedAt h U a) (t : Choice e U q) :
    translationTest h t ↔ passes h t := by
  refine and_congr Iff.rfl (and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_))
  · exact ⟨fun e => (left_translation h t y).mp e.2,
      fun v => ⟨left_regular r g t y,(left_translation h t y).mpr v⟩⟩
  exact ⟨fun e => (right_translation h t y).mp e.2,
    fun v => ⟨right_regular r g t y,(right_translation h t y).mpr v⟩⟩

theorem isUnit_iff [UpToFour width] (w : Closed h U.marks a) (r : U.Recursive) (t : Choice e U q) :
    isUnit w q ↔ translationTest h t :=
  (test_choice w r t).trans (translation_iff ((cellular_iff _).mpr r) ((closedAt_iff a r).mp w) t).symm

/-- Each actual product tower is recursive. The projections are strict covers
and the two actions are strict unit-preserving maps. The only additional
conditions on e are the idempotence and the two equivalences. -/
theorem proposition_14_2_strict [UpToFour width] (w : Closed h U.marks a) (r : U.Recursive)
    (q : Cells.Hom U.layer x x) (e : d+1+n ≤ width) :
    (isUnit w q ↔ ∃ t : Choice e U q, translationTest h t) ∧
    (isUnit w q ↔ ∀ t : Choice e U q, translationTest h t) := by
  obtain ⟨t⟩ := lemma_14_1_cells e (inner_bound e) r q
  exact ⟨⟨fun v => ⟨t,(isUnit_iff w r t).mp v⟩,fun ⟨s,k⟩ => (isUnit_iff w r s).mpr k⟩,
    ⟨fun v s => (isUnit_iff w r s).mp v,fun k => (isUnit_iff w r t).mpr (k t)⟩⟩

theorem both_spans [UpToFour width] (r : Cellular U) (g : ClosedAt h U a) (v : intrinsicUnit h e q)
    (t : Choice e U q) (y : A.X a) :
    (leftSpan h t y).Equivalence ∧ (rightSpan h t y).Equivalence :=
  let p := (translation_iff r g t).mpr ((strict_choices r g e q).mp v t)
  ⟨p.2.1 y,p.2.2 y⟩

end
end WeakUnits.Cells.Native.J
