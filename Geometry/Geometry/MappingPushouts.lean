module
public import Geometry.RealizedPushout
public import Geometry.PresheafFamilies

@[expose] public section

/-! # The derived mapping test on a pushout with arbitrary simplicial parameters -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

open MonoidalCategory

theorem tensor_square (w : IsPushout a b c d) (M : SSet.{0}) :
    IsPushout (tensorMap a (𝟙 M)) (tensorMap b (𝟙 M))
      (tensorMap c (𝟙 M)) (tensorMap d (𝟙 M)) := by
  apply IsPushout.iff_app.mpr
  intro x
  simp only [tensorMap,tensorHom_id]
  exact (w.app x).map (tensorRight M)

theorem pre_comp (a : F ⟶ G) (c : G ⟶ K) (T : Full C) :
    pre (a ≫ c) T = pre c T ≫ pre a T := rfl

theorem mapping_square (w : IsPushout a b c d) (T : Full C) :
    IsPullback (pre c T) (pre d T) (pre a T) (pre b T) := by
  apply IsPullback.mk'
  · rw [← pre_comp,w.w,pre_comp]
  · intro M u v p q
    apply (represent K T M).injective
    apply (tensor_square w M).hom_ext
    · exact congrArg (represent G T M) p
    exact congrArg (represent H T M) q
  intro M u v p
  have e := congrArg (represent F T M) p
  rw [precompose,precompose] at e
  let l := (tensor_square w M).desc (represent G T M u) (represent H T M v) e
  refine ⟨(represent K T M).symm l,(represent G T M).injective ?_,(represent H T M).injective ?_⟩
  · rw [precompose,Equiv.apply_symm_apply]
    exact (tensor_square w M).inl_desc _ _ _
  rw [precompose,Equiv.apply_symm_apply]
  exact (tensor_square w M).inr_desc _ _ _

end
end WeakUnits.Geometry.Sites
