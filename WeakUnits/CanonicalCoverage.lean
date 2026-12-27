module
public import WeakUnits.CoherentRecognition
public import WeakUnits.FiniteMapping

@[expose] public section

/-! # Every recursive tower satisfies the boundary tests for its canonical label -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}


theorem covers_equiv {Z : B → Pre (theta n)}
    (q : Family U Y) (p : Family U Z) (f : ∀ a, Transform (Y a) (Z a))
    (e : ∀ a, (q a).seq (arrow (site n) (f a)) = p a)
    (k : ∀ a, CompleteSegal (Y a)) (l : ∀ a, CompleteSegal (Z a))
    (w : ∀ a, Realization.Pointwise (f a)) : Covers U q ↔ Covers U p :=
  (PositiveFamily.restriction q).symm.trans
    ((PositiveFamily.invariant q p _ e
      (fun a => GlobeTest.good ((Forms.thetaForms n).restrict_fibrant (k a).fibrant.injective))
      (fun a => GlobeTest.good ((Forms.thetaForms n).restrict_fibrant (l a).fibrant.injective)) w).trans
    (PositiveFamily.restriction p))

theorem canonical (r : U.Recursive) : Covers U U.label := by
  induction U with
  | last L =>
    apply (PositiveFamily.exact_iff (Tower.last L).label).mp
    refine ⟨Labels.covers_point (Tower.last L).marks,?_⟩
    intro a x y e
    change ClassOf (Tower.last L).marks a x y at e
    rw [Labels.ground_eq] at e
    exact e
  | step h A U ih =>
    let V := Tower.step h A U
    refine ⟨fun a => Labels.dense (V.marks a),?_⟩
    exact (covers_equiv (U := U) U.label (individual V.label)
      (Labels.inclusion V.marks) (Labels.inclusion_agrees V.marks)
      U.complete (hom_complete V.label V.complete) r.correct).mp (ih r.tail)

theorem truncated (r : U.Recursive) (a) : Top (U.real a) := by
  cases n with
  | zero => exact Labels.zero_shape U.marks a
  | succ n => exact r.truncated a

end
end WeakUnits.Cells.Native.Recognition
