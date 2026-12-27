module
public import Geometry.CompleteLocalization
public import Geometry.LargeHomotopies

@[expose] public section

/-! # Complete Segal equivalences detected on the Mathlib mapping spaces -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B C D : Diagram.{u}}

open Rezk.Kan (Invertible Homotopic atEnd evaluate)
open Tamsamani.Transfer (cylinder)
universe w z

variable {R S T : Diagram.{1}}

def tested : MorphismProperty Diagram.{1} :=
  fun _ _ f => ∀ Z : Diagram.{1}, Complete Z → Large.IsHomotopyEquivalence (pre f Z)

theorem tested_iff (f : R ⟶ S) : tested f ↔ completeEquivalences f := by
  constructor
  · intro h Z k
    have e : Invertible (Rezk.Kan.restrict (readMap f) (read (write Z))) :=
      Large.homotopy_equivalence.mpr (h _ ((complete_iff _).mpr k))
    rw [read_write] at e
    exact e
  intro h Z k
  exact Large.homotopy_equivalence.mp (h k)

theorem tested_eq : tested = completeEquivalences := by
  funext R S f
  exact propext (tested_iff f)

theorem isIso_realize (f : R ⟶ S) : IsIso (realizeHo.map f) ↔
    ∀ Z : Diagram.{1}, Complete Z → Large.IsHomotopyEquivalence (pre f Z) :=
  ((tested_iff f).trans (test_iff f)).symm

theorem mathlib_localization : realizeHo.IsLocalization tested := by
  rw [tested_eq]
  infer_instance

theorem rlp_implies (f : R ⟶ S) (h : ∀ Z : Diagram.{1}, Complete Z → RLP (pre f Z)) :
    IsIso (realizeHo.map f) :=
  (isIso_realize f).mpr fun _ k =>
    Large.homotopy_equivalence.mp (((rlp _ _).mp (h _ k)).invertible)

instance (R : Diagram.{1}) : IsIso (realizeHo.map (insert R)) :=
  rlp_implies _ (fun _ => universal R)

end
end WeakUnits.Geometry.Bisimplicial
