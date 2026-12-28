module
public import Geometry.AllCellComponents

@[expose] public section

/-! # Exact cell classes for all strict representatives of a coherent rectangular labelling -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

open Rectangular (Label Same restrictLabel Covered)
variable {U : Tower w S n} {Y : B → Pre (theta n)}
    (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) (v : Label U Y)

include k t

theorem rectangular_classes (q : Recognition.Family U Y) (e : Same (restrictLabel q) v) :
    Covered v ↔ ExactCells U q :=
  (Rectangular.representative_iff k e).trans ⟨exact_cells q k t,covered q⟩

theorem some_representative :
    Covered v ↔ ∃ q : Recognition.Family U Y, Same (restrictLabel q) v ∧ ExactCells U q := by
  obtain ⟨q,e⟩ := Rectangular.represent k v
  exact ⟨fun h => ⟨q,e,(rectangular_classes k t v q e).mp h⟩,fun ⟨r,s,p⟩ =>
    (rectangular_classes k t v r s).mpr p⟩

theorem every_representative :
    Covered v ↔ ∀ q : Recognition.Family U Y, Same (restrictLabel q) v → ExactCells U q := by
  obtain ⟨q,e⟩ := Rectangular.represent k v
  exact ⟨fun h p f => (rectangular_classes k t v p f).mp h,
    fun h => (rectangular_classes k t v q e).mpr (h q e)⟩

end
end WeakUnits.Geometry.RecognitionTest
