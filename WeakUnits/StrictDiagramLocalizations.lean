module
public import WeakUnits.DiagramLocalizations
public import WeakUnits.StrictDiagramRefinement

@[expose] public section

/-! # Localizing intrinsic four-dimensional diagrams for every small relative index -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

open Cells.Native Cells.Native.CellModel
open Rezk.Kan
open Rewriting.Construction.Tower.Replacement
open Theta.Positive.Rect.Multi (four_laws)
open Tamsamani.Coordinates.Completion (sets_laws)

theorem strict_theta (I : Relative.{0,0}) :
    LocalizedInverses (post I CellModel.realization) (post I fromTheta) :=
  localized I theta_diagrams CellModel.laws weak_laws identities (MG.globular_ids _)

theorem strict_folded (I : Relative.{0,0}) :
    LocalizedInverses (post I folded) (post I fromFolded) :=
  localized I folded_diagrams CellModel.laws four_laws identities (MG.folded_ids _)

theorem strict_sets (I : Relative.{0,0}) :
    LocalizedInverses (post I toSets) (post I fromSets) :=
  localized I sets_diagrams CellModel.laws (sets_laws 4) identities (MG.tam_ids _)

theorem strict_infinity (I : Relative.{0,0}) :
    MG.Equivalence (post I CellModel.realization) ∧
    MG.Equivalence (post I folded) ∧ MG.Equivalence (post I toSets) :=
  ⟨(strict_theta I).infinity,(strict_folded I).infinity,(strict_sets I).infinity⟩

theorem strict_ordinary (I : Relative.{0,0}) :
    Equivalence (post I CellModel.realization).induced ∧
    Equivalence (post I folded).induced ∧ Equivalence (post I toSets).induced :=
  ⟨(strict_theta I).ordinary,(strict_folded I).ordinary,(strict_sets I).ordinary⟩

theorem strict_refinement (I : Relative.{0,0}) : SingleRefinement (category I (CellModel.source 4)) :=
  refinement I CellModel.single_refinement

end
end WeakUnits.Ordinary.Diagrams
