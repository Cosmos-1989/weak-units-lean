module
public import Geometry.FinalPresentations
public import Geometry.FinalProperParts
public import WeakUnits.WeightedLocalPair

@[expose] public section

/-! # The two ordinary colimits over the full category of nondegenerate labelled presentations -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N)

abbrev boundary := FinalParts.diagram (includeLabel W a) (Support.thetaSystem n) (proper W a)

def toShapes : boundary W a ⟶ fullShapes N r :=
  FinalParts.toShapes (includeLabel W a) (Support.thetaSystem n) (proper W a)

theorem leg (p : Labelled N r) :
    (toShapes W a).app p = (ProperFaces.J (Support.thetaSystem n) p.data.shape).ι :=
  FinalParts.leg _ _ (proper W a) p

theorem transition {p q : Labelled N r} (u : p ⟶ q) :
    (boundary W a).map u ≫ (ProperFaces.J (Support.thetaSystem n) q.data.shape).ι =
      (ProperFaces.J (Support.thetaSystem n) p.data.shape).ι ≫ (fullShapes N r).map u := by
  rw [← leg W a,← leg W a]
  exact (toShapes W a).naturality u

def totalCocone : Cocone (fullShapes N r) :=
  (collected (W.earlier r)).whisker (includeLabel W a)

def boundaryCocone : Cocone (boundary W a) :=
  FinalParts.cocone _ _ (proper W a)

def represents : IsColimit (totalCocone W a) :=
  letI := final W a k
  FinalParts.total _

def represents_boundary : IsColimit (boundaryCocone W a) :=
  letI := final W a k
  FinalParts.colimit _ _ (proper W a)

def induced : asFunctor (W.L r).asPre ⟶ asFunctor (W.M r) :=
  (represents_boundary W a k).desc
    ((Cocone.precompose (toShapes W a)).obj (totalCocone W a))

theorem induced_eq : induced W a k = write (W.L r).embed :=
  letI := final W a k
  FinalParts.induced _ _ (proper W a)

theorem monic : Mono (induced W a k) := by
  rw [induced_eq]
  exact (comparison_eq (W.earlier r) (W.earlier r)) ▸
    PresentationColimits.monic (W.earlier r) (W.earlier r)

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
