module
public import Geometry.PuncturedCofibrations
public import Geometry.PresentationPairTheorem
public import WeakUnits.PuncturedCoordinates

@[expose] public section

/-! # The punctured strings use the same shapes and transitions as the two ordinary colimits -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (s : Erasure.Suitable A)

def orderIso : IsoCat (Labelled.Punctured N r) (Obj (Fibre.proper N r)) :=
  Labelled.puncturedIso (s.rigid ⟨r,a⟩)

def pathIso :
    diagram (Join.Nerves.simp (Fibre.proper N r)) ≅ CategoryTheory.nerve (Labelled.Punctured N r) :=
  nerveIso _ ≪≫ (nerveOfIso (orderIso a s)).symm

abbrev point (i : Labelled.Punctured N r) : (Fibre.proper N r).Obj := ⟨i.obj.data,i.property⟩

theorem chart_shape (i : Labelled.Punctured N r) :
    (W.punctured a s).src (point i) = (Labelled.shape N r).obj i.obj := rfl

theorem chart_arrow {i j : Labelled.Punctured N r} (f : i ⟶ j) :
    (W.punctured a s).operator (i := point i) (j := point j)
      (leOfHom ((orderIso a s).functor.map f)) = (Labelled.shape N r).map f.hom :=
  W.operator_eq a s (point i) (point j) f.hom.val f.hom.property.1 f.hom.property.2

theorem chart_part (i : Labelled.Punctured N r) :
    cut (W.L r) ((W.punctured a s).label (point i)) =
      (Support.thetaSystem n).proper i.obj.data.shape :=
  (W.punctured a s).proper_cut (point i)

theorem chart_leg (i : Labelled.Punctured N r) :
    write ((W.punctured a s).chart (point i)) = (totalCocone W a).ι.app i.obj := by
  ext x f
  exact W.augmentation a s (point i) f

theorem face_leg (i : Labelled.Punctured N r) :
    (boundaryCocone W a).ι.app i.obj ≫ write (W.L r).embed =
      (ProperFaces.J (Support.thetaSystem n) i.obj.data.shape).ι ≫
        write ((W.punctured a s).chart (point i)) := by
  rw [chart_leg,← leg W a]
  rfl

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
