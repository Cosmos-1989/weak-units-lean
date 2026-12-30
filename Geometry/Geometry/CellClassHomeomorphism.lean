module
public import Geometry.AutomaticLocalizedEquivalence
public import Geometry.BoundaryGroupMaps
public import WeakUnits.IntrinsicDKTheorem

@[expose] public section

/-! # Parallel cell classes as discrete spaces, naturally in labelled squares -/
namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent head)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B D : Type} {n d w : ℕ} {S : Signature B d w} {T : Signature D d w}
    {f : FaceMap S T} {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z}

def classSpace (U : Tower w S n) (i : B) : TopCat := @TopCat.of (Quot (equivalent U i)) ⊥

instance (U : Tower w S n) (i : B) : DiscreteTopology (classSpace U i) := ⟨rfl⟩

def discreteClasses {i : B} (a : Classifies (equivalent U i) (cell q i)) :
    classSpace U i ≃ₜ labels ((Y i).obj (theta n).pt) where
  toEquiv := a.quotient.trans (homeomorphism _).toEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def classesHomeo {i : B} (a : Classifies (equivalent U i) (cell q i)) :
    classSpace U i ≃ₜ ZerothHomotopy (space ((Y i).obj (theta n).pt)) :=
  (discreteClasses a).trans (homeomorphism _).symm

theorem classesHomeo_apply {i : B} (a : Classifies (equivalent U i) (cell q i))
    (x : classSpace U i) : classesHomeo a x = a.quotient x :=
  (homeomorphism _).symm_apply_apply (a.quotient x)

theorem classesHomeo_map (g : LabelSquare p q r) (i : B)
    (a : Classifies (equivalent U i) (cell q i))
    (b : Classifies (equivalent V (f.map i)) (cell r (f.map i))) (x : classSpace U i) :
    Based.components (LabelMap.atPoint g i) (classesHomeo a x) =
      classesHomeo b (LabelMap.push g i a b x) := by
  erw [classesHomeo_apply a x,classesHomeo_apply b (LabelMap.push g i a b x)]
  exact LabelMap.commutes g i a b x

end
end WeakUnits.Geometry.RecognitionTest
