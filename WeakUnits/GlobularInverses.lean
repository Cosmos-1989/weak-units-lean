module
public import WeakUnits.GlobularSections
public import WeakUnits.GlobularPresentations
public import WeakUnits.TransportDiagramInverses
public import WeakUnits.PairedRealizations

@[expose] public section

/-! # The two-sided localization theorems for the original recursive source -/

namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
open Ordinary (RelFun DiagramInverses LocalizedInverses)
open Rewriting.Construction.Tower.Replacement
open Rezk.Kan
open Theta.Positive.Rect.Multi (truncated four_laws)
open Tamsamani.Coordinates.Completion (sets_laws)
noncomputable section

theorem source_laws : Rezk.WeakLaws (source 4) :=
  FourNerve.iso.laws withHoms_laws

theorem theta_diagrams : DiagramInverses (realization 4) fromTheta :=
  FourNerve.iso.transport (by rw [FourNerve.realization_eq]; exact Algebraic.theta)

theorem folded_diagrams : DiagramInverses (folded 4) fromFolded :=
  FourNerve.iso.transport (by rw [folded_eq]; exact Algebraic.four)

theorem sets_diagrams : DiagramInverses (toSets 4) fromSets :=
  FourNerve.iso.transport (by rw [sets_eq]; exact Algebraic.sets)

/-- The same relative functors act on all inverting functor spaces,
the full relative nerves and the ordinary localized categories. -/
theorem theta_inverses : LocalizedInverses (realization 4) fromTheta :=
  theta_diagrams.localize_both source_laws weak_laws (identities _) (MG.globular_ids _)

theorem folded_inverses : LocalizedInverses (folded 4) fromFolded :=
  folded_diagrams.localize_both source_laws four_laws (identities _) (MG.folded_ids _)

theorem sets_inverses : LocalizedInverses (toSets 4) fromSets :=
  sets_diagrams.localize_both source_laws (sets_laws 4) (identities _) (MG.tam_ids _)

end
end WeakUnits.Cells.Native.Globular
