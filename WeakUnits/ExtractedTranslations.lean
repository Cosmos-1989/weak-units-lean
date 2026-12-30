module
public import WeakUnits.ExtractedCoordinates

@[expose] public section

/-! # The extracted strict product and the intrinsic arrays have the same translation tests -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test test_iff)
open Labels.Arrays (table liftEntry)
open Shift (includeAt restrictAt view compare comparison)
open Shift.Homs (H multiply compose)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {V : Tower w A.next n} {h : d < w}
    (r : (Tower.step h A V).Recursive) (b : d+1+n ≤ w) {a : B} {x y z : A.X a}
    {t : (theta n).Obj}
theorem left_iff (p : Vertex (H r b x x)) (y : A.X a) (t : (theta n).Obj) :
    HEquiv (left (structureAt r b a) p y t) ↔
      Test (((array r a).fst x x y).val t) (((array r a).snd x x y).val t)
        (((array r a).out x x y).val t) (lifted r b p t) := by
  refine (test_iff (product_equiv (H r b x x) (H r b x y) t)
    ((multiply r b x x y).send.val t) (visit p t)).symm.trans ?_
  refine (Test.targets (Shift.comparison r.tail b (bd x x) t)
    (Shift.comparison r.tail b (bd x y) t)).trans ?_
  rw [visit_image]
  exact Test.transfer (pointwise r b x x y t)
    (congrArg (fun m => Transform.val m t) (projection₁ r b x x y))
    (congrArg (fun m => Transform.val m t) (projection₂ r b x x y))
    (congrArg (fun m => Transform.val m t) (output r b x x y))

theorem right_iff (p : Vertex (H r b x x)) (y : A.X a) (t : (theta n).Obj) :
    HEquiv (right (structureAt r b a) p y t) ↔
      Test (((array r a).snd y x x).val t) (((array r a).fst y x x).val t)
        (((array r a).out y x x).val t) (lifted r b p t) := by
  refine (test_iff (Pasting.Translation.flip (product_equiv (H r b y x) (H r b x x) t))
    ((multiply r b y x x).send.val t) (visit p t)).symm.trans ?_
  refine (Test.targets (Shift.comparison r.tail b (bd x x) t)
    (Shift.comparison r.tail b (bd y x) t)).trans ?_
  rw [visit_image]
  exact Test.transfer (pointwise r b y x x t)
    (congrArg (fun m => Transform.val m t) (projection₂ r b y x x))
    (congrArg (fun m => Transform.val m t) (projection₁ r b y x x))
    (congrArg (fun m => Transform.val m t) (output r b y x x))

end
end WeakUnits.Cells.Native.Enrichment.Extraction
