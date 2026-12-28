module
public import Geometry.CollapseLeftKan
public import Geometry.SkeletonComparison
public import Geometry.DiagramPullback

@[expose] public section

/-! # The lower diagram is recovered by restriction along a fully faithful inclusion -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

namespace Collapse

variable (h : Theta.FullyFaithful H.i) (F : Full D)

def recoverLower (h : Theta.FullyFaithful H.i) (F : Full D) :
    F ≅ res H.i ⋙ extend H F where
  hom := insert H F
  inv := {
    app := fun x => F.map (opHom (Reduction.inverse h x.unop))
    naturality := by
      intro x y f
      change F.map (opHom (H.r.map (H.i.map f.unop))) ≫ F.map (opHom _) =
        F.map (opHom _) ≫ F.map f
      rw [← F.map_comp,← F.map_comp]
      exact congrArg (fun a => F.map (opHom a)) (Reduction.inverse_natural h f.unop).symm
  }
  hom_inv_id := by
    apply NatTrans.ext
    funext x
    change F.map (opHom (H.counit x.unop)) ≫ F.map (opHom (Reduction.inverse h x.unop)) = 𝟙 _
    rw [← F.map_comp]
    exact (congrArg (fun a => F.map (opHom a)) (Reduction.counit_left h x.unop)).trans
      (F.map_id _)
  inv_hom_id := by
    apply NatTrans.ext
    funext x
    change F.map (opHom (Reduction.inverse h x.unop)) ≫ F.map (opHom (H.counit x.unop)) = 𝟙 _
    rw [← F.map_comp]
    exact (congrArg (fun a => F.map (opHom a)) (Reduction.counit_right h x.unop)).trans
      (F.map_id _)

theorem natural {F G : Full D} (f : F ⟶ G) :
    (res H.i).whiskerLeft ((res H.r).whiskerLeft f) ≫ (recoverLower h G).inv =
      (recoverLower h F).inv ≫ f :=
  NatTrans.ext (funext fun x => (f.naturality (opHom (Reduction.inverse h x.unop))).symm)

theorem label {F : Pre D} (a : Transform F (X.pull H.i)) :
    (recoverLower h (simplicial F)).hom ≫ transform ((H.extend a).pull H.i) = transform a := by
  refine Eq.trans ?_ (congrArg transform (H.restrict_extend a))
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem extended {F : Pre D} (a : Transform F (X.pull H.i)) :
    transform ((H.extend a).pull H.i) = (recoverLower h (simplicial F)).inv ≫ transform a :=
  (Iso.eq_inv_comp _).mpr (label h a)

end Collapse

end
end WeakUnits.Geometry.Sites.Skeleton
