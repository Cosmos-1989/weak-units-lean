module
public import Geometry.DiscreteRealization
public import Geometry.GroupEquivalence

@[expose] public section

/-! # Contractible path components and higher homotopy groups of zero-types -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace ComponentsOfSpace

open scoped Topology.Homotopy

theorem joined_labels {x y : space X} : Joined x y ↔ label X x = label X y := by
  refine ⟨constant,fun h => ?_⟩
  have e : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
    (homeomorphism X).injective h
  exact Quotient.exact e

theorem component_eq (x : space X) : pathComponent x = label X ⁻¹' {label X x} := by
  ext y
  rw [mem_pathComponent_iff,joined_labels]
  exact eq_comm

theorem component_contractible (k : Truncated X) (x : space X) :
    ContractibleSpace (pathComponent x) := by
  rw [component_eq]
  exact (projection k).fibres _

theorem constant_cube {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {N : Type*} [Nonempty N] {a : A} (p : Ω^ N A a) (t : N → I) : p.val t = a := by
  exact (p.val.continuous.isConst_of_preconnectedSpace t 0).trans
    (p.property _ ⟨Classical.arbitrary N,.inl rfl⟩)

theorem discrete_group (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    (N : Type*) [Nonempty N] (a : A) : Subsingleton (HomotopyGroup N A a) := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with | _ p =>
  induction y using Quotient.inductionOn with | _ q =>
  have e : p = q := Subtype.ext (ContinuousMap.ext fun t =>
    (constant_cube p t).trans (constant_cube q t).symm)
  rw [e]

theorem vanishing (k : Truncated X) (N : Type*) [Fintype N] [Nonempty N] (x : space X) :
    Subsingleton (HomotopyGroup N (space X) x) := by
  let E := (deformation k).equivalence
  have := discrete_group (labels X) N (E.toFun x)
  exact ⟨fun _ _ => (Based.bijective N E x).injective (Subsingleton.elim _ _)⟩

/-- The component splitting, arbitrary changes of base, and all
positive homotopy groups, without a choice of distinguished vertex. -/
structure ZeroType (X : Pasting.Simp) : Prop where
  reduction : Fibrewise.Universal (label X)
  components : ∀ x : space X, ContractibleSpace (pathComponent x)
  groups : ∀ (N : Type) [Fintype N] [Nonempty N] (x : space X),
    Subsingleton (HomotopyGroup N (space X) x)

theorem zeroType (k : Truncated X) : ZeroType X :=
  ⟨projection k,component_contractible k,vanishing k⟩

end ComponentsOfSpace

end
end WeakUnits.Geometry
