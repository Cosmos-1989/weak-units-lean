module
public import Geometry.PrismTopology
public import Mathlib.Topology.Covering.Quotient

@[expose] public section

/-! # A covering detecting ordered edge products in any discrete group -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} {m n k : ℕ}

/-- For a labelled simplex, read off the mass assigned to each group
element in each initial interval. At most one element has a strict
majority on any interval, and a short enough interval has a majority. -/
@[ext] structure Profile (G : Type) where
  mass : Point 1 → G → ℝ
  unique : ∀ q g h, q.weights 0 < 2 * mass q g → q.weights 0 < 2 * mass q h → g = h
  witness : ∃ q g, q.weights 0 < 2 * mass q g

instance : TopologicalSpace (Profile G) := TopologicalSpace.induced Profile.mass inferInstance

theorem continuous_mass : Continuous (Profile.mass (G := G)) := continuous_induced_dom

theorem mass_at (q : Point 1) (g : G) : Continuous (fun u : Profile G => u.mass q g) :=
  (continuous_apply g).comp ((continuous_apply q).comp continuous_mass)

variable [Group G]

instance : MulAction G (Profile G) where
  smul a u := {
    mass := fun q g => u.mass q (a⁻¹ * g)
    unique := fun q g h v w => mul_left_cancel (u.unique q _ _ v w)
    witness := by
      obtain ⟨q,g,e⟩ := u.witness
      exact ⟨q,a * g,by simpa using e⟩
  }
  one_smul u := by
    apply Profile.ext
    funext q g
    change u.mass q ((1 : G)⁻¹ * g) = u.mass q g
    simp
  mul_smul a b u := by
    apply Profile.ext
    funext q g
    change u.mass q ((a * b)⁻¹ * g) = u.mass q (b⁻¹ * (a⁻¹ * g))
    rw [mul_inv_rev,mul_assoc]

instance : ContinuousConstSMul G (Profile G) where
  continuous_const_smul a := continuous_induced_rng.mpr
    (continuous_pi_iff.mpr fun q => continuous_pi_iff.mpr fun g => mass_at q (a⁻¹ * g))

abbrev Orbit (G : Type) [Group G] := Quotient (MulAction.orbitRel G (Profile G))

def proj : Profile G → Orbit G := Quotient.mk _

theorem separated : IsQuotientCoveringMap (proj (G := G)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint u := by
    obtain ⟨q,g,e⟩ := u.witness
    refine ⟨{p | q.weights 0 < 2 * p.mass q g},
      (isOpen_lt continuous_const (continuous_const.mul (mass_at q g))).mem_nhds e,?_⟩
    rintro a ⟨_,⟨v,h,rfl⟩,k⟩
    have l := v.unique q (a⁻¹ * g) g k h
    exact (inv_mul_eq_iff_eq_mul.mp l).symm.trans (one_mul g).symm |> mul_right_cancel

theorem cover : IsCoveringMap (proj (G := G)) := separated.isCoveringMap

end Holonomy

end
end WeakUnits.Geometry
