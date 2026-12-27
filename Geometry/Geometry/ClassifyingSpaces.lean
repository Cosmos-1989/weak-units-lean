module
public import Geometry.LargeTransfer
public import Geometry.ComponentAction
public import WeakUnits.NerveVerticalEquivalence

@[expose] public section

/-! # Homotopy groups of the actual classifying diagram in each string degree -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Tamsamani Rezk Rezk.Kan
open scoped Topology Topology.Homotopy
open scoped BigOperators

namespace Classifying
variable {X Y : Space.{1} 1} {f : Tamsamani.Hom X Y}

abbrev level (X : Space.{1} 1) (k : ℕ) := Large.space (layer X k)

def onLevel (f : Tamsamani.Hom X Y) (k : ℕ) : C(level X k,level Y k) :=
  (Large.realize (levelMap f k)).hom

/-- In every horizontal degree the original map is a topological
homotopy equivalence. The maps on components and positive homotopy
groups are the actual induced maps, at all points of the realization. -/
def Comparison (f : Tamsamani.Hom X Y) : Prop :=
  ∀ k : ℕ,
    (∃ E : ContinuousMap.HomotopyEquiv (level X k) (level Y k), E.toFun = onLevel f k) ∧
    (∃ e : ZerothHomotopy (level X k) ≃ₜ ZerothHomotopy (level Y k),
      ∀ x, e (.mk x) = .mk (onLevel f k x)) ∧
    ∀ (x : level X k) (n : ℕ),
      ∃ e : π_ (n+1) (level X k) x ≃* π_ (n+1) (level Y k) (onLevel f k x),
        ∀ p : Ω^ (Fin (n+1)) (level X k) x, e ⟦p⟧ = ⟦Based.image (onLevel f k) p⟧

def equivalence (s : Resolved f) (k : ℕ) :
    ContinuousMap.HomotopyEquiv (level X k) (level Y k) :=
  Large.equivalence (s.degree k)

theorem of_resolved (s : Resolved f) : Comparison f := by
  intro k
  let E := equivalence s k
  exact ⟨⟨E,rfl⟩,⟨Based.componentIso E,fun _ => rfl⟩,fun x n =>
    ⟨Based.groupIso (Fin (n+1)) E x,fun p => Based.groupIso_apply E p⟩⟩

end Classifying

end
end WeakUnits.Geometry
