module
public import Geometry.TwoModelLifting

@[expose] public section

/-! # The cartesian pushout product, evaluated at the unique object -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}
open CategoryTheory.MonoidalCategory
variable (u : A ⟶ B) (i : K ⟶ L)
local instance : ModelCategory SSet.{0} := model

abbrev boundary := (Sites.PushoutProduct.domain (constant.map u) i).obj star
abbrev baseFace : B ⊗ K ⟶ boundary u i := (Sites.PushoutProduct.edge (constant.map u) i).app star
abbrev parameterFace : A ⊗ L ⟶ boundary u i := (Sites.PushoutProduct.side (constant.map u) i).app star
abbrev joinMap : boundary u i ⟶ B ⊗ L := (Sites.PushoutProduct.corner (constant.map u) i).app star

theorem product_square (h : Mono u) (k : Mono i) :
    IsPushout (u ⊗ₘ 𝟙 K) (𝟙 A ⊗ₘ i) (baseFace u i) (parameterFace u i) := by
  have m : Mono (constant.map u) := inferInstanceAs (Mono (diagrams.functor.map u))
  exact evaluate.map_isPushout (Sites.PushoutProduct.push (constant.map u) i m k)

theorem monic_product : Mono (joinMap u i) :=
  (NatTrans.mono_iff_mono_app _).mp (Sites.PushoutProduct.monic (constant.map u) i) star

theorem weak_product (h : Mono u) (k : Mono i) (e : WeakEquivalence u ∨ WeakEquivalence i) :
    WeakEquivalence (joinMap u i) := by
  have m : Mono (constant.map u) := inferInstanceAs (Mono (diagrams.functor.map u))
  apply (weak _).mpr
  suffices t : P.tested (Sites.PushoutProduct.corner (constant.map u) i) from
    (Sites.Presented.basic_iff _).mp t star
  rcases e with l | r
  · exact Sites.PushoutProduct.left _ _ P m k
      ((Sites.Presented.basic_iff _).mpr fun _ => (weak u).mp l)
  exact Sites.PushoutProduct.right _ _ P k ((weak i).mp r)

end
end WeakUnits.Geometry.SingleSite
