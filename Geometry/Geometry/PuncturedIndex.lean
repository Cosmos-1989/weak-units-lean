module
public import Geometry.PuncturedCocones
public import Geometry.StrictChartRestriction

@[expose] public section

/-! # Deleting the globular chart before forming the two simplicial replacements -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N) {I : Type} [SmallCategory I]
    (E : IsoCat I (Labelled N r)) (U : ObjectProperty I)
    (e : ∀ i, U i ↔ (E.functor.obj i).data.Proper) (s : Erasure.Suitable A)

def puncture : IsoCat U.FullSubcategory (Labelled.Punctured N r) :=
  StrictComputad.selected E U (Labelled.proper N r) e

def strings :
    diagram (Join.Nerves.simp (Fibre.proper N r)) ≅ CategoryTheory.nerve U.FullSubcategory :=
  pathIso a s ≪≫ (nerveOfIso (puncture E U e)).symm

abbrev atPoint (i : U.FullSubcategory) := point ((puncture E U e).functor.obj i)

theorem source_at (i : U.FullSubcategory) :
    (W.punctured a s).src (atPoint E U e i) = (domains E).obj i.obj :=
  chart_shape W a s ((puncture E U e).functor.obj i)

theorem refinement_at {i j : U.FullSubcategory} (f : i ⟶ j) :
    (W.punctured a s).operator (i := atPoint E U e i) (j := atPoint E U e j)
      (leOfHom ((orderIso a s).functor.map ((puncture E U e).functor.map f))) =
      (domains E).map f.hom :=
  chart_arrow W a s ((puncture E U e).functor.map f)

theorem leg_at (i : U.FullSubcategory) :
    write ((W.punctured a s).chart (atPoint E U e i)) = (whole W a E).ι.app i.obj :=
  chart_leg W a s ((puncture E U e).functor.obj i)

theorem boundary_at (i : U.FullSubcategory) :
    (part W a E).ι.app i.obj ≫ write (W.L r).embed =
      (inclusion W a E).app i.obj ≫ write ((W.punctured a s).chart (atPoint E U e i)) := by
  rw [inclusion_app]
  exact face_leg W a s ((puncture E U e).functor.obj i)

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
