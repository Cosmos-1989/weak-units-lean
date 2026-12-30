module
public import Geometry.StrictGlobeColimit

@[expose] public section

/-! # The strict nerve and the two coordinate changes in the attaching span -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ} {P : Tests V n}
    {u v z w : (theta n).Obj}
    (h : P.ForFaces u v) (R : P.Shell z) (D : P.Ball z) (S : P.Shell w)
    (d : GlobeFaces (Support.thetaSystem n) z w)

open Rewriting.Computad Sites.FreeAttachment Theta.NerveStep
variable {I : Type} {X Y : Base V}
    (B : P.Ball w) (a : I → Bool → (globe P z ⟶ X))

open Sites Sites.Repeated

def nerve (P : Tests V n) : Base V ⥤ Sites.Full (theta n) where
  obj X := simplicial (P.nerve X.val).const
  map f := transform (P.map f).const
  map_id _ := read_injective (Transform.ext fun _ _ x => V.right x)
  map_comp f g := read_injective (Transform.ext fun _ _ x => (V.assoc x f g).symm)

variable {K L : SetPre (theta n)}

def display (e : SetIso K L) : simplicial K.const ≅ simplicial L.const where
  hom := transform e.to.const
  inv := transform e.inv.const
  hom_inv_id := read_injective (Transform.ext fun _ _ x => e.left x)
  inv_hom_id := read_injective (Transform.ext fun _ _ x => e.right x)

def copiesIso (I : Type) (e : SetIso K L) : Repeated.sum I K ≅ Repeated.sum I L :=
  Limits.Sigma.mapIso (f := summands I K) (g := summands I L) fun _ => display e

def images (p : I → (X ⟶ Y)) :
    Repeated.sum I (P.nerve X.val) ⟶ (nerve P).obj Y :=
  Limits.Sigma.desc (f := summands I (P.nerve X.val)) (fun i => (nerve P).map (p i))

theorem summand_images (p : I → (X ⟶ Y)) (i : I) :
    Sigma.ι (summands I (P.nerve X.val)) i ≫ images (P := P) p = (nerve P).map (p i) :=
  Sigma.ι_comp_desc _ _

theorem assign (m : I → (rim S ⟶ X)) :
    (copiesIso I S.iso).hom ≫ images (P := P) m = boundaries (family S m) := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc,copiesIso,Sigma.ι_mapIso_hom,Category.assoc,summand_images]
  unfold boundaries Repeated.desc
  erw [Sigma.ι_comp_desc]
  rfl

theorem cells (t : I → (globe P w ⟶ Y)) :
    (copiesIso I B.iso).hom ≫ images (P := P) t = labels (B := P.nerve Y.val) (z := w) t := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc,copiesIso,Sigma.ι_mapIso_hom,Category.assoc,summand_images]
  unfold FreeAttachment.labels Repeated.desc
  erw [Sigma.ι_comp_desc]
  exact read_injective (Transform.ext fun _ _ x =>
    congrArg (fun f => V.mul f (t i)) (B.action x))

end
end WeakUnits.Geometry.Unital.Boundaries
