module
public import Geometry.CellComponentQuotient

@[expose] public section

/-! # Identification of cell classes with path components for every complete target -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

variable {U : Tower w S n} {Y : B → Pre (theta n)} (q : Recognition.Family U Y)

theorem cell_image (a : B) {f : Transform (U.real a) (Y a)}
    (v : (U.label a).seq (Positive.arrow (site n) f) = q a) (x : U.layer.X a) :
    homeomorphism _ (cell q a x) =
      ((Y a).obj (theta n).pt).cls
        (((f.val (theta n).pt).app (Labels.entry U.marks (name U x)))) := by
  refine (send_class q a (name U x)).trans ?_
  exact congrArg (fun t : Mor (U.nerve a) (restrict (site n) (Y a)) =>
    ((Y a).obj (theta n).pt).cls ((t.val (theta n).pt).app (m := 0) (name U x))) v.symm

theorem cell_detects (r : U.Recursive) (a : B) {f : Transform (U.real a) (Y a)}
    (w : Realization.Pointwise f) (v : (U.label a).seq (Positive.arrow (site n) f) = q a)
    (x y : U.layer.X a) : equivalent U a x y ↔ cell q a x = cell q a y := by
  rw [← Tower.Coord.classes r]
  refine Iff.trans ?_ (homeomorphism _).injective.eq_iff
  rw [cell_image q a v,cell_image q a v]
  exact ⟨fun h => congrArg (f.val (theta n).pt).components h,(w _).one⟩

/-- The tests only require surjectivity below the top degree. They
nevertheless determine the complete kernel at every earlier degree. -/
theorem classifies_cells (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (s : Covers U q) (a : B) :
    Classifies (equivalent U a) (cell q a) := by
  obtain ⟨r,p⟩ := Recognition.realization k t s
  obtain ⟨f,w,v⟩ := p a
  exact ⟨cell_onto q s a,cell_detects q r a w v⟩

def cellIso (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) (s : Covers U q)
    (a : B) : Quot (equivalent U a) ≃ ZerothHomotopy (space ((Y a).obj (theta n).pt)) :=
  (classifies_cells q k t s a).quotient

theorem cellIso_apply (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) (s : Covers U q)
    (a : B) (x : U.layer.X a) : cellIso q k t s a (Quot.mk _ x) = cell q a x := rfl

end
end WeakUnits.Geometry.RecognitionTest
