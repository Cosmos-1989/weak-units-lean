module
public import Geometry.HornComparison
public import Geometry.ModelPushoutProduct

@[expose] public section

/-! # Simplicial lifting with model structures on both categories -/
namespace WeakUnits.Geometry.Sites.PushoutProduct
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)
  (P : Presented I)
local instance : ModelCategory SSet.{0} := SingleSite.model

theorem sm7_models : letI := Recognition.model P
    Cofibration u → Fibration p →
    Fibration (restriction u p) ∧
      ((WeakEquivalence u ∨ WeakEquivalence p) → WeakEquivalence (restriction u p)) := by
  let := Recognition.model P
  intro a b
  have m := (Recognition.left P u).mp a
  have k := (Recognition.fibration P p).mp b
  exact ⟨(SingleSite.right _).mpr (ordinary u p P m k),
    fun e => (SingleSite.weak _).mpr ((sm7 u p P a b).2 e).2⟩

variable {Z : Full I} {a : tensor B K ⟶ Z} {b : tensor A L ⟶ Z}
  (w : IsPushout (tensorMap u (𝟙 K)) (tensorMap (𝟙 A) i) a b)

include w in
theorem product_models : letI := Recognition.model P
    Cofibration u → Cofibration i →
    Cofibration (w.desc _ _ (commutes u i)) ∧
      ((WeakEquivalence u ∨ WeakEquivalence i) → WeakEquivalence (w.desc _ _ (commutes u i))) := by
  let := Recognition.model P
  intro h k
  have d := product u i P w h ((SingleSite.left i).mp k)
  exact ⟨d.1,fun e => d.2 (e.imp_right (SingleSite.weak i).mp)⟩

end
end WeakUnits.Geometry.Sites.PushoutProduct
