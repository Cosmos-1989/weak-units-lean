module
public import Geometry.KanQuillenTests

@[expose] public section

/-! # The cartesian model axiom for Mathlib Kan fibrations -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
noncomputable section
variable {K L A B : SSet.{0}}
local instance : ModelCategory SSet.{0} := model

open MonoidalCategory

theorem product (u : A ⟶ B) (i : K ⟶ L) {Z : SSet.{0}} {a : B ⊗ K ⟶ Z} {b : A ⊗ L ⟶ Z}
    (s : IsPushout (u ⊗ₘ 𝟙 K) (𝟙 A ⊗ₘ i) a b) (h : Cofibration u) (k : Cofibration i) :
    Cofibration (s.desc _ _ (SingleSite.commutes u i)) ∧
      ((WeakEquivalence u ∨ WeakEquivalence i) →
        WeakEquivalence (s.desc _ _ (SingleSite.commutes u i))) := by
  have r := SingleSite.product u i s ((SingleSite.left u).mpr ((cofibration u).mp h))
    ((SingleSite.left i).mpr ((cofibration i).mp k))
  exact ⟨(cofibration _).mpr ((SingleSite.left _).mp r.1),fun e =>
    (weak _).mpr ((SingleSite.weak _).mp (r.2 (e.imp
      (fun a => (SingleSite.weak _).mpr ((weak _).mp a))
      (fun b => (SingleSite.weak _).mpr ((weak _).mp b)))))⟩

end
end WeakUnits.Geometry.KanQuillen
