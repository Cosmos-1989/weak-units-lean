module
public import Geometry.TwoCommonTargets

@[expose] public section

/-! # Pulling a marked localization unit back through a comparison of presentations -/
namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open SimplicialHo (Categorical Related)
variable {C D E : Relative.{1,0}} {X : SSet.{1}}
    {F : RelFun C D} {G : RelFun D C} {U : RelFun D E} {V : RelFun E D}
    {c : original D ⟶ X} {t : original E ⟶ X}
variable [(weak D).IsMultiplicative] [(weak C).IsMultiplicative]

theorem precompose_unit (h : Categorical (inducedQuasi F))
    (a : IsLocalization (marked D) c) :
    IsLocalization (marked C) (originalMap F ≫ c) := by
  let _ := a.target
  obtain ⟨r,e,k⟩ := from_canonical a
  have v := ((isLocalization C).post_iff (inducedQuasi F ≫ r)).mpr
    (Joyal.Marked.test_comp h k)
  rw [← Category.assoc,quasiUnit_natural,Category.assoc,e] at v
  exact v

theorem OverTarget.precompose_iso (l : OverTarget U V c t)
    (h : Categorical (inducedQuasi F)) (e : G.follow F = .identity D) :
    OverTarget (F.follow U) (V.follow G) (originalMap F ≫ c) t := by
  let _ := l.left.target
  refine ⟨precompose_unit h l.left,l.right,?_,?_⟩
  · exact Joyal.related_pre l.forward (originalMap F)
  · have eq : originalMap G ≫ originalMap F = 𝟙 _ :=
      congrArg (fun a : RelFun D D => originalMap a) e
    change Related t (originalMap V ≫ originalMap G ≫ originalMap F ≫ c)
    rw [← Category.assoc (originalMap G),eq,Category.id_comp]
    exact l.backward

end
end WeakUnits.Geometry.Localization
