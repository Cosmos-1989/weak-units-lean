module
public import Geometry.LargeSimplexCharts
public import Geometry.TruncatedSpaces
public import WeakUnits.TamsamaniZero

@[expose] public section

/-! # Realization of a discrete set of arbitrary small functions in the large universe -/
namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite Tamsamani Convexity
open scoped Simplicial
noncomputable section
namespace Charts
variable {m n : ℕ} {X Y : Space.{1} 0} {B : TopCat.{1}}

variable (A : Type 1)

def disc (A : Type 1) : TopCat.{1} := @TopCat.of A ⊥

instance discrete (A : Type 1) : DiscreteTopology (disc A) := ⟨rfl⟩

abbrev constant (A : Type 1) := Tamsamani.Zero.pointwise A

def points : Tamsamani.Hom (constant A) (singular (disc A)) where
  app {_ n} x := ((disc A).toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.const _ x)
  nat _ _ _ := rfl

def select : disc A ⟶ space (constant A) :=
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  TopCat.ofHom (⟨fun x => vertex (constant A) x,continuous_of_discreteTopology⟩ :
    C(disc A,space (constant A)))

theorem reduce (s : A) (p : Point n) :
    chart (constant A) s p = select A s := by
  refine (restriction (X := constant A) (Delta.drop n) s p).trans ?_
  exact congrArg (chart (constant A) (n := 0) s) (Subsingleton.elim _ _)

theorem left_inv : adj _ _ (points A) ≫ select A = 𝟙 (space (constant A)) := by
  rw [← adj_post,← universal_eq (constant A)]
  apply congrArg (adj _ _)
  apply Tamsamani.Hom.ext
  rintro ⟨⟩ n s
  apply ((space (constant A)).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p
  exact (reduce A s p).symm

def discreteHomeo : space (constant A) ≃ₜ disc A where
  toFun := (adj _ _ (points A)).hom
  invFun := (select A).hom
  left_inv x := ConcreteCategory.congr_hom (left_inv A) x
  right_inv x := chart_adj (points A) (n := 0) x (StdSimplex.single 0)
  continuous_toFun := (adj _ _ (points A)).hom.continuous
  continuous_invFun := (select A).hom.continuous

end Charts
end
end WeakUnits.Geometry.Large
