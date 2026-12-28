module
public import WeakUnits.CellSourceIso
public import WeakUnits.GlobularInverses

@[expose] public section

/-! # Two-sided localizations of the category defined intrinsically on cells -/

namespace WeakUnits.Cells.Native.CellModel
open Tower (Strict)
open Tower.Strict (Marked)
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat}

open Theta Theta.Site Theta.Positive
open Ordinary (DiagramInverses LocalizedInverses)
open Rewriting.Construction.Tower.Replacement
open Rezk.Kan
open Theta.Positive.Rect.Multi (truncated four_laws)
open Tamsamani.Coordinates.Completion (sets_laws)

theorem laws : Rezk.WeakLaws (source 4) := iso.laws Globular.source_laws

theorem identities : MG.Ids (source 4) := by
  intro X
  exact ofGlobular.weak _ (Globular.identities 4 (toModel X))

def realization := toGlobular.follow (Globular.realization 4)
def folded := toGlobular.follow (Globular.folded 4)
def toSets := toGlobular.follow (Globular.toSets 4)
def fromTheta := Globular.fromTheta.follow ofGlobular
def fromFolded := Globular.fromFolded.follow ofGlobular
def fromSets := Globular.fromSets.follow ofGlobular

theorem theta_diagrams : DiagramInverses realization fromTheta :=
  iso.transport Globular.theta_diagrams

theorem folded_diagrams : DiagramInverses folded fromFolded :=
  iso.transport Globular.folded_diagrams

theorem sets_diagrams : DiagramInverses toSets fromSets :=
  iso.transport Globular.sets_diagrams

theorem theta_inverses : LocalizedInverses realization fromTheta :=
  theta_diagrams.localize_both laws weak_laws identities (MG.globular_ids _)

theorem folded_inverses : LocalizedInverses folded fromFolded :=
  folded_diagrams.localize_both laws four_laws identities (MG.folded_ids _)

theorem sets_inverses : LocalizedInverses toSets fromSets :=
  sets_diagrams.localize_both laws (sets_laws 4) identities (MG.tam_ids _)

theorem theorem_1_2 : MG.Equivalence realization := theta_inverses.infinity
theorem corollary_15_2 : MG.Equivalence toSets := sets_inverses.infinity

end
end WeakUnits.Cells.Native.CellModel
