module
public import Geometry.WeightedOrdinaryColimits
public import Geometry.ProperChartTransport

@[expose] public section

/-! # Changing the names in the proper-face diagram over the same representables -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
open CategoryTheory Opposite Limits
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open Theta.NerveStep
open FullComparison (asFunctor)
noncomputable section
variable {n : ℕ} {X Y : SetPre (theta n)} {A : Part X} {B : Part Y}
    (W : Weights A) (V : Weights B) {f : NatMap X Y} (h : Pulls f)
    {r : X.obj (topGlobe n).obj} (a : ¬ A.has r) (b : ¬ B.has (f.app r))
/-- The two copies of each proper-face subpresheaf are literally
the same. Naturality uses the monomorphism into the representable. -/
def facesIso : boundary W a ≅ Labelled.send h r ⋙ boundary V b :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro p q u
    let J := (ProperFaces.J (Support.thetaSystem n) q.data.shape).ι
    apply (cancel_mono J).mp
    change ((boundary W a).map u ≫ 𝟙 _) ≫ J =
      (𝟙 _ ≫ (boundary V b).map ((Labelled.send h r).map u)) ≫ J
    rw [Category.comp_id,Category.id_comp]
    exact (transition W a u).trans (transition V b ((Labelled.send h r).map u)).symm)

theorem square :
    (facesIso W V h a b).hom ≫ Functor.whiskerLeft (Labelled.send h r) (toShapes V b) =
      toShapes W a := by
  apply NatTrans.ext
  funext p
  change 𝟙 _ ≫ (toShapes V b).app ((Labelled.send h r).obj p) = (toShapes W a).app p
  rw [Category.id_comp,leg,leg]
  rfl

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
