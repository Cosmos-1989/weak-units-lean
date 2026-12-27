module
public import WeakUnits.AlgebraicComparison
public import WeakUnits.OrdinaryDiagramInverses

@[expose] public section

/-! # Both localizations of the two cellwise models from a single comparison -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun OnDiagrams DiagramInverses Zigzag)
open Rewriting.Construction.Tower.Replacement
open Native.FourNerve
noncomputable section

open Rezk.Kan
open Tamsamani.Recursive.Essential (tupleSets tupleSets_eq)
open Tamsamani.Coordinates.Completion (sets_laws)

/-- A direct consequence of the independently stated diagram theorem.
The same functor works before Segal completion, on complete localization
models and on ordinary categories of fractions. -/
theorem corollary_15_2 :
    ∃ F : RelFun source (tupleSets.{0} 4), Resolved (Rezk.nerveMap F) ∧
      MG.Equivalence F ∧ Ordinary.Equivalence F.induced := by
  obtain ⟨F,G,d⟩ := corollary_diagrams
  have w : Rezk.WeakLaws (tupleSets.{0} 4) := by rw [tupleSets_eq]; exact sets_laws 4
  have z : MG.Ids (tupleSets.{0} 4) := by rw [tupleSets_eq]; exact MG.tam_ids 4
  exact ⟨F,d.nerve laws w,d.localization laws w ids z,d.ordinary⟩

end
end WeakUnits.Cells.Algebraic
