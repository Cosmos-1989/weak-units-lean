module
public import Geometry.RestrictionCounit
public import Geometry.MappingPushouts
public import Geometry.SmallInternalHom

@[expose] public section

/-! # Fully faithful right extension on mapping complexes and localization after restriction -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

theorem pre_identity (F G : Full C) : pre (𝟙 F) G = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Transform.ext fun _ _ _ => rfl

def changeSource (e : F ≅ G) (A : Full C) : Mapping G A ≅ Mapping F A where
  hom := pre e.hom A
  inv := pre e.inv A
  hom_inv_id := by rw [← pre_comp,e.inv_hom_id,pre_identity]
  inv_hom_id := by rw [← pre_comp,e.hom_inv_id,pre_identity]

def ranMappings (h : Theta.FullyFaithful i) (T U : Full D) :
    Mapping ((ran i).obj T) ((ran i).obj U) ≅ Mapping T U :=
  enriched _ (counit i U) ≪≫ changeSource (recovered h T).symm U

theorem ran_pre (h : Theta.FullyFaithful i) (u : T ⟶ U) (V : Full D) :
    pre ((ran i).map u) ((ran i).obj V) ≫ (ranMappings h T V).hom =
      (ranMappings h U V).hom ≫ pre u V := by
  have e : (recovered h T).inv ≫ (res i).whiskerLeft ((ran i).map u) =
      u ≫ (recovered h U).inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
    exact ran_natural _ _
  simp only [ranMappings,Iso.trans_hom]
  rw [← Category.assoc,show pre _ _ ≫ (enriched _ _).hom =
    (enriched _ (counit i V)).hom ≫ _ from restrict_pre (counit i V) ((ran i).map u),
    Category.assoc,Category.assoc]
  exact congrArg (fun a => (enriched _ (counit i V)).hom ≫ pre a V) e

theorem ran_post (h : Theta.FullyFaithful i) (V : Full D) (u : T ⟶ U) :
    post _ ((ran i).map u) ≫ (ranMappings h V U).hom =
      (ranMappings h V T).hom ≫ post V u := by
  simp only [ranMappings,Iso.trans_hom]
  rw [← Category.assoc,show post _ _ ≫ (enriched _ _).hom =
    (enriched _ (counit i T)).hom ≫ _ from restrict_ran i ((ran i).obj V) u,
    Category.assoc,Category.assoc]
  rfl

theorem cut_equivalence {f : F ⟶ G} {T : Full D} (i : Theta.Fun D C) :
    Large.IsHomotopyEquivalence (pre f ((ran i).obj T)) ↔
      Large.IsHomotopyEquivalence (pre ((res i).whiskerLeft f) T) :=
  Small.square (enriched G (counit i T)) (enriched F (counit i T))
    (restrict_pre (counit i T) f)

theorem restrict_segal_equivalence {A B : Full (theta (n+1))} {f : A ⟶ B}
    (w : SegalSpace.equivalences (Support.thetaSystem (n+1)) f) :
    SegalSpace.equivalences (Support.thetaSystem n)
      ((res (Reduction.top n).i).whiskerLeft f) :=
  (SegalSpace.tested _).mpr fun _ h =>
    (cut_equivalence _).mp ((SegalSpace.tested _).mp w _ (ran_segal h))

end
end WeakUnits.Geometry.Sites.Skeleton
