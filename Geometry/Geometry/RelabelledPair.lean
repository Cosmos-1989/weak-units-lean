module
public import Geometry.WeightedOrdinaryColimits
public import Geometry.DimensionLabels
public import WeakUnits.UnfoldColimit

@[expose] public section

/-! # Changing coordinates in the two ordinary colimits without changing domain shapes -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N) {I : Type} [SmallCategory I]
    (E : IsoCat I (Labelled N r))

abbrev domains := E.functor ⋙ Labelled.shape N r
abbrev representables := domains E ⋙ CategoryTheory.yoneda
abbrev faces := E.functor ⋙ boundary W a

def inclusion : faces W a E ⟶ representables E :=
  Functor.whiskerLeft E.functor (toShapes W a)

theorem inclusion_app (i : I) :
    (inclusion W a E).app i = (ProperFaces.J (Support.thetaSystem n) ((domains E).obj i)).ι :=
  leg W a (E.functor.obj i)

def whole : Cocone (representables E) := (totalCocone W a).whisker E.functor
def part : Cocone (faces W a E) := (boundaryCocone W a).whisker E.functor

def whole_colimit : IsColimit (whole W a E) :=
  (represents W a k).whiskerEquivalence E.toEquivalence

def part_colimit : IsColimit (part W a E) :=
  (represents_boundary W a k).whiskerEquivalence E.toEquivalence

def arrow : asFunctor (W.L r).asPre ⟶ asFunctor (W.M r) :=
  (part_colimit W a k E).desc
    ((Cocone.precompose (inclusion W a E)).obj (whole W a E))

theorem arrow_eq : arrow W a k E = write (W.L r).embed := by
  symm
  exact (part_colimit W a k E).uniq
    ((Cocone.precompose (inclusion W a E)).obj (whole W a E))
    (write (W.L r).embed) (fun _ => rfl)

theorem mono_arrow : Mono (arrow W a k E) := by
  rw [arrow_eq,← induced_eq W a k]
  exact monic W a k

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
