module
public import Geometry.RecursivePieceMaps
public import WeakUnits.TamRecCriterion

@[expose] public section

/-! # Testing a natural transformation on the categorical hom pullbacks -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Ends
open Spine
variable (h : Inner A) (t : Tuple (expand A) m)
variable (k : Inner B) (f : A ⟶ B)

/-- Require the pullback-induced map to be a lower equivalence at
each ordered pair of vertices. -/
def Local (h : Inner A) (k : Inner B) (f : A ⟶ B) : Prop :=
  ∀ x y : vertices (Z A),
    maps n (restrictMap h k f (pair (expand A) x y)).hom

theorem local_iff :
    Local h k f ↔ ∀ z : Tuple (expand A) 1, DK (fibreNat (expandMap f) z) := by
  constructor
  · intro v z
    have e : z = pair (expand A) (z 0) (z 1) := pair_ext rfl rfl
    rw [e]
    exact (detects h _ k f).mp (v _ _)
  intro v x y
  exact (detects h _ k f).mpr (v _)

theorem criterion (a : admissible (n+1) A) (b : admissible (n+1) B) :
    maps (n+1) f ↔
      Ordinary.EssentiallySurjective (ordinaryMap ((tuples_iff _).mp a)
        ((tuples_iff _).mp b) (expandMap f)) ∧ Local (inner a) (inner b) f := by
  rw [local_iff]
  exact dk_criterion _ _ _

end Ends
end
end WeakUnits.Geometry.Multi.Iteration
