module
public import Geometry.PrismFamily
public import Geometry.PrismCover
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-! # Continuous descent along the closed prism triangulation -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

theorem hausdorff (n : ℕ) : T2Space (Point n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space

theorem quotient (n : ℕ) : Topology.IsQuotientMap (projection (n := n)) := by
  have : T2Space (Point n) := hausdorff _
  have : T2Space (Point 1) := hausdorff _
  have hc : Continuous (projection (n := n)) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      (StdSimplex.continuous_map ℝ (base i)).prodMk (StdSimplex.continuous_map ℝ (tick i))
  exact hc.isClosedMap.isQuotientMap hc (covers n)

variable {B : Type*} [TopologicalSpace B] (E : Family n B)

def sample (z : Fin (n+1) × Point (n+1)) := E.val (base z.1) (tick z.1) z.2

def pick (w : Point n × Point 1) := sample E ((covers n w).choose)

theorem compute (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) :
    pick E (StdSimplex.map a z,StdSimplex.map t z) = E.val a t z := by
  have r := (covers n (StdSimplex.map a z,StdSimplex.map t z)).choose_spec
  exact same E (congrArg Prod.fst r) (congrArg Prod.snd r)

def assemble : C(Point n × Point 1,B) where
  toFun := pick E
  continuous_toFun := by
    apply (quotient n).continuous_iff.mpr
    have h : pick E ∘ projection = sample E := funext fun z =>
      compute E (base z.1) (tick z.1) z.2
    rw [h]
    exact continuous_prod_of_discrete_left.mpr fun i => (E.val (base i) (tick i)).continuous

theorem assembly (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) :
    assemble E (StdSimplex.map a z,StdSimplex.map t z) = E.val a t z := compute E a t z

end Prism

end
end WeakUnits.Geometry
