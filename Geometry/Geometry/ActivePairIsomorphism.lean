module
public import Geometry.ActivePairColimits

@[expose] public section

/-! # The actual boundary-to-whole maps form isomorphic arrows -/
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
theorem leg_induced (p : Labelled X r) :
    (boundaryCocone W a).ι.app p ≫ induced W a k =
      (toShapes W a).app p ≫ (totalCocone W a).ι.app p :=
  (represents_boundary W a k).fac _ p

private theorem commute {C : Type 1} [Category.{0} C] {I J K M N P Q : C}
    (α : I ⟶ J) (β : J ⟶ K) (γ : I ⟶ K)
    (d : I ⟶ M) (e : J ⟶ N) (t : K ⟶ P) (s : K ⟶ Q)
    (u : M ⟶ N) (v : P ⟶ Q) (i : M ⟶ P) (j : N ⟶ Q)
    (h₁ : d ≫ u = α ≫ e) (h₂ : e ≫ j = β ≫ s)
    (h₃ : α ≫ β = γ) (h₄ : d ≫ i = γ ≫ t) (h₅ : t ≫ v = s) :
    d ≫ u ≫ j = d ≫ i ≫ v := by
  rw [← Category.assoc,h₁,Category.assoc,h₂,← Category.assoc,h₃,
    ← Category.assoc d,h₄,Category.assoc,h₅]

theorem pair_square :
    (boundaryIso W V h a b k l u).hom ≫ induced V b l =
      induced W a k ≫ (totalIso W V h a b k l u).hom := by
  apply (represents_boundary W a k).hom_ext
  intro p
  exact commute _ _ _ _ _ _ _ _ _ _ _
    (boundary_leg W V h a b k l u p) (leg_induced V b l ((Labelled.send h r).obj p))
    (NatTrans.congr_app (square W V h a b) p) (leg_induced W a k p) (total_leg W V h a b k l u p)

def pairIso :
    Arrow.mk (write (W.L r).embed) ≅ Arrow.mk (write (V.L (f.app r)).embed) :=
  Arrow.isoMk (boundaryIso W V h a b k l u) (totalIso W V h a b k l u) (by
    rw [← induced_eq W a k,← induced_eq V b l]
    exact pair_square W V h a b k l u)

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
