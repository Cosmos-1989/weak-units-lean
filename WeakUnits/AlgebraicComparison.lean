module
public import WeakUnits.AlgebraicSource
public import WeakUnits.DiagramRealization
public import WeakUnits.TupleModel

@[expose] public section

/-! # Corollary 15.2 in terms of the intrinsic tests and Tamsamani sets -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun OnDiagrams DiagramInverses Zigzag)
open Rewriting.Construction.Tower.Replacement
open Native.FourNerve
noncomputable section

open Tamsamani.Recursive.Essential (tupleSets tupleSets_eq)
open Tamsamani.Coordinates.Completion (toTam fromTam)

/-- There are strict relative functors both ways. On every small
diagram of strict models the first composite is connected to the
original diagram by a zigzag of objectwise Dwyer–Kan equivalences.
On Tamsamani four-categories the reverse comparison is global. -/
theorem corollary_diagrams :
    ∃ F : RelFun source (tupleSets.{0} 4), ∃ G : RelFun (tupleSets.{0} 4) source,
      DiagramInverses F G := by
  rw [tupleSets_eq]
  exact ⟨toRecursive.follow toTam,fromTam.follow fromRecursive,inverse.comp sets⟩

end
end WeakUnits.Cells.Algebraic
