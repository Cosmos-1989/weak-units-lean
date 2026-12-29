module
public import Geometry.PointwiseCube

@[expose] public section

/-! # Products of weak equivalences between fibrant objects -/
namespace WeakUnits.Geometry.ProperPullbacks
open CategoryTheory Limits HomotopicalAlgebra
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]

variable {J : Type} [HasProducts.{0} C] {A B : J → C}

theorem acyclic_product (u : ∀ j, A j ⟶ B j)
    (h : ∀ j, trivialFibrations C (u j)) : WeakEquivalence (Limits.Pi.map u) :=
  ((mem_trivialFibrations_iff _).mp
    (MorphismProperty.limMap _ (fun j => h j.as))).2

theorem product (u : ∀ j, A j ⟶ B j)
    (a : ∀ j, IsFibrant (A j)) (b : ∀ j, IsFibrant (B j))
    (h : ∀ j, WeakEquivalence (u j)) : WeakEquivalence (Limits.Pi.map u) := by
  let d (j) : FibrantBrownFactorization (u j) := Classical.choice inferInstance
  let l := Limits.Pi.map (fun j => (d j).i)
  let r := Limits.Pi.map (fun j => (d j).r)
  let p := Limits.Pi.map (fun j => (d j).p)
  have wr : WeakEquivalence r := acyclic_product _ (fun j =>
    (mem_trivialFibrations_iff _).mpr ⟨by infer_instance,by infer_instance⟩)
  have wp : WeakEquivalence p := acyclic_product _ (fun j =>
    (mem_trivialFibrations_iff _).mpr ⟨by infer_instance,by infer_instance⟩)
  have e : l ≫ r = 𝟙 _ := by simp [l,r,Limits.Pi.map_comp_map,Limits.Pi.map_id]
  have wl : WeakEquivalence l := weakEquivalence_of_postcomp_of_fac e
  have s : l ≫ p = Limits.Pi.map u := by
    unfold l p
    rw [Limits.Pi.map_comp_map]
    exact congrArg Limits.Pi.map (funext fun j => (d j).fac)
  rw [← s]
  infer_instance

end
end WeakUnits.Geometry.ProperPullbacks
