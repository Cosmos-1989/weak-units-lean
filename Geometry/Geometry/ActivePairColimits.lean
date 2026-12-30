module
public import Geometry.ActiveFaceDiagrams

@[expose] public section

/-! # Both colimits are carried by the reindexing of presentations -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
open CategoryTheory Opposite Limits
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open Theta.NerveStep
open FullComparison (asFunctor)
noncomputable section
variable {n : ℕ} {X Y : SetPre (theta n)} {A : Part X} {B : Part Y}
    (W : Weights A) (V : Weights B) {f : NatMap X Y} (h : Pulls f)
    {r : X.obj (topGlobe n).obj} (a : ¬ A.has r) (b : ¬ B.has (f.app r))
variable (k : Dimension.Effective X) (l : Dimension.Effective Y) (u : Fibre.Rigid X r)
def totalIso : asFunctor (W.M r) ≅ asFunctor (V.M (f.app r)) :=
  (represents W a k).coconePointUniqueUpToIso
    ((represents V b l).whiskerEquivalence (Labelled.reindex h r u).toEquivalence)

def boundaryIso : asFunctor (W.L r).asPre ≅ asFunctor (V.L (f.app r)).asPre :=
  (represents_boundary W a k).coconePointUniqueUpToIso
    ((IsColimit.precomposeHomEquiv (facesIso W V h a b) _).symm
      ((represents_boundary V b l).whiskerEquivalence (Labelled.reindex h r u).toEquivalence))

theorem total_leg (p : Labelled X r) :
    (totalCocone W a).ι.app p ≫ (totalIso W V h a b k l u).hom =
      (totalCocone V b).ι.app ((Labelled.send h r).obj p) :=
  (represents W a k).comp_coconePointUniqueUpToIso_hom
    ((represents V b l).whiskerEquivalence (Labelled.reindex h r u).toEquivalence) p

theorem boundary_leg (p : Labelled X r) :
    (boundaryCocone W a).ι.app p ≫ (boundaryIso W V h a b k l u).hom =
      (facesIso W V h a b).hom.app p ≫ (boundaryCocone V b).ι.app ((Labelled.send h r).obj p) :=
  (represents_boundary W a k).comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv (facesIso W V h a b) _).symm
      ((represents_boundary V b l).whiskerEquivalence (Labelled.reindex h r u).toEquivalence)) p

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
