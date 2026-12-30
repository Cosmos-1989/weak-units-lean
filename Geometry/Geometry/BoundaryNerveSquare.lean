module
public import Geometry.BoundaryNerves

@[expose] public section

/-! # The full boundary-to-globe leg is a monomorphism after taking nerves -/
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

def edges (I : Type) :
    Repeated.sum I (P.nerve S.obj) ⟶ Repeated.sum I (P.nerve (P.shape w)) :=
  Repeated.map I (P.map (inc h S B))

theorem leg_square (I : Type) :
    (copiesIso I S.iso).hom ≫ edges h S B I =
      rimsMap I w ≫ (copiesIso I B.iso).hom := by
  apply Sigma.hom_ext
  intro i
  unfold edges copiesIso rimsMap Repeated.map
  erw [← Category.assoc,Sigma.ι_mapIso_hom,Category.assoc,Sigma.ι_map,
    ← Category.assoc (Sigma.ι _ i),Sigma.ι_map,Category.assoc,Sigma.ι_mapIso_hom,
    ← Category.assoc,← Category.assoc]
  exact congrArg (fun f => f ≫ Sigma.ι _ i)
    (congrArg (fun f : NatMap (Tests.Shell.boundary w) (P.nerve (P.shape w)) =>
      transform f.const) (S.evaluates_into h B))

theorem mono (I : Type) : Mono (edges h S B I) := by
  have r := leg_square h S B I
  have j : Mono (rimsMap I w) := FreeAttachment.mono I w
  rw [show edges h S B I =
    (copiesIso I S.iso).inv ≫ (rimsMap I w ≫ (copiesIso I B.iso).hom) by
      rw [← r,Iso.inv_hom_id_assoc]]
  infer_instance

variable {m : I → (rim S ⟶ X)} {l : X ⟶ Y} {t : I → (globe P w ⟶ Y)}
    (k : ∀ i, inc h S B ≫ t i = m i ≫ l)

include k in
theorem square_commutes :
    images (P := P) m ≫ (nerve P).map l = edges h S B I ≫ images (P := P) t := by
  apply Sigma.hom_ext
  intro i
  unfold edges Repeated.map
  erw [← Category.assoc,summand_images,← Functor.map_comp,← Category.assoc,
    Sigma.ι_map,Category.assoc,summand_images]
  exact (congrArg (nerve P).map (k i).symm).trans ((nerve P).map_comp _ _)

end
end WeakUnits.Geometry.Unital.Boundaries
