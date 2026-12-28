module
public import Geometry.EnrichedRestriction

@[expose] public section

/-! # The enriched left extension by collapse and its effect on Segal equivalences -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace Collapse
variable (H : Reduction C D) (T : Full D) (F : Full C)

def restrict : Mapping (extend H T) F ⟶ Mapping T (res H.i ⋙ F) :=
  cut H.i _ _ ≫ pre (insert H T) _

theorem square (u : K ⟶ Mapping (extend H T) F) :
    represent T _ K (u ≫ restrict H T F) =
      adjunction H (tensor T K) F (represent _ _ K u) := by
  rw [restrict,← Category.assoc,precompose,cut_family]
  refine Eq.trans ?_ (formula H (tensor T K) (G := F) (represent _ _ K u)).symm
  have e : tensorMap (insert H T) (𝟙 K) = insert H (tensor T K) := by
    apply NatTrans.ext
    funext x
    simp only [tensorMap,MonoidalCategory.tensorHom_id]
    rfl
  exact congrArg (fun a => a ≫ (res H.i).whiskerLeft (represent _ _ K u)) e

def families (K : SSet.{0}) :
    (K ⟶ Mapping (extend H T) F) ≃ (K ⟶ Mapping T (res H.i ⋙ F)) :=
  (represent _ _ K).trans ((adjunction H (tensor T K) F).trans (represent _ _ K).symm)

theorem families_eq (u : K ⟶ Mapping (extend H T) F) :
    u ≫ restrict H T F = families H T F K u :=
  (represent _ _ _).injective ((square H T F u).trans
    ((represent T (res H.i ⋙ F) K).apply_symm_apply _).symm)

theorem invertible : IsIso (restrict H T F) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  change Function.Bijective (fun v : K ⟶ Mapping (extend H T) F => v ≫ restrict H T F)
  simp only [families_eq]
  exact (families H T F K).bijective

def enriched : Mapping (extend H T) F ≅ Mapping T (res H.i ⋙ F) :=
  letI := invertible H T F
  asIso (restrict H T F)

theorem enriched_pre {T : Full D} (u : T ⟶ U) :
    pre ((res H.r).whiskerLeft u) F ≫ (enriched H T F).hom =
      (enriched H U F).hom ≫ pre u (res H.i ⋙ F) := by
  have e : insert H T ≫ (res H.i).whiskerLeft ((res H.r).whiskerLeft u) =
      u ≫ insert H U := NatTrans.ext (funext fun x => u.naturality (opHom (H.counit x.unop)))
  exact congrArg (fun a => cut H.i (extend H U) F ≫ pre a (res H.i ⋙ F)) e

theorem enriched_post {F : Full C} (v : F ⟶ G) :
    post _ v ≫ (enriched H T G).hom =
      (enriched H T F).hom ≫ post T ((res H.i).whiskerLeft v) := rfl

end Collapse

theorem cut_segal {X : Full (theta (n+1))} (k : SegalSpace.Local (Support.thetaSystem (n+1)) X) :
    SegalSpace.Local (Support.thetaSystem n) (res (Reduction.top n).i ⋙ X) :=
  (SegalSpace.local_iff _ _).mpr
    (Theta.Positive.Outer.UnitPaths.Globe.segal ((SegalSpace.local_iff _ _).mp k))

theorem collapse_segal_equivalence {A B : Full (theta n)} {f : A ⟶ B}
    (w : SegalSpace.equivalences (Support.thetaSystem n) f) :
    SegalSpace.equivalences (Support.thetaSystem (n+1))
      ((res (Reduction.top n).r).whiskerLeft f) := by
  refine (SegalSpace.tested _).mpr fun X h => ?_
  exact (Small.square (Collapse.enriched _ B X) (Collapse.enriched _ A X)
    (Collapse.enriched_pre (Reduction.top n) X f)).mpr ((SegalSpace.tested _).mp w _ (cut_segal h))

end
end WeakUnits.Geometry.Sites.Skeleton
