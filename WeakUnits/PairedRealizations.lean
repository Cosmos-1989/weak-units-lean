module
public import WeakUnits.CellwiseLocalization
public import WeakUnits.DirectLocalization

@[expose] public section

/-! # The realization, its section and their composites after localization -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun OnDiagrams DiagramInverses Zigzag)
open Rewriting.Construction.Tower.Replacement
open Native.FourNerve
noncomputable section

open Ordinary (LocalizedInverses)
open Rezk.Kan
open Tamsamani.Recursive.Essential (tupleSets)
open Tamsamani.Coordinates.Completion (toTam fromTam sets_laws)
open Theta.Positive.Rect.Multi (realizeFour chooseFour four_laws)

/-- The two actual functors of Section 13 on the recursive source. -/
theorem theta_pair : LocalizedInverses realizationFunctor sectionFunctor :=
  theta.localize_both withHoms_laws weak_laws MG.source_ids MG.theta_ids

theorem four_pair : LocalizedInverses realizeFour chooseFour :=
  four.localize_both withHoms_laws four_laws MG.source_ids (MG.folded_ids 4)

theorem sets_pair : LocalizedInverses toTam fromTam :=
  sets.localize_both withHoms_laws (sets_laws 4) MG.source_ids (MG.tam_ids 4)

/-- The comparison selected by the standalone statement of Corollary
15.2 gives the prescribed inverse in both universal properties. -/
theorem corollary_pair :
    ∃ (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source),
      DiagramInverses F G ∧ LocalizedInverses F G := by
  obtain ⟨F,G,h⟩ := corollary_diagrams
  exact ⟨F,G,h,h.localize_both laws (Tamsamani.tuple_laws 4) ids (Tamsamani.tuple_ids 4)⟩

end
end WeakUnits.Cells.Algebraic
