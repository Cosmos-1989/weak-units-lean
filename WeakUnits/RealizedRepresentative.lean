module
public import WeakUnits.UniversalRepresentative
public import WeakUnits.RealizationAdjunction

@[expose] public section

/-! # The completed comparison on the strict globular representative -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Realization
abbrev realization := Realization.realize U.marks
abbrev realizationLabel := Realization.insert U.marks

theorem complete_realization : Outer.CompleteSegal U.realization := Realization.complete U.marks

def compare (c : Outer.Rezk X) : Transform U.realization X :=
  Classical.choose (Realization.extend U.marks (U.targetComplete c) (U.adjoint c))

theorem extends_adjoint (c : Outer.Rezk X) :
    (Completion.unit U.attached).thenMap (U.compare c) = U.adjoint c :=
  Classical.choose_spec (Realization.extend U.marks (U.targetComplete c) (U.adjoint c))

theorem square (c : Outer.Rezk X) :
    U.realizationLabel.seq (arrow (site 4) (U.compare c)) = U.labelling :=
  (congrArg (fun v => U.universal.seq (arrow (site 4) v)) (U.extends_adjoint c)).trans
    (U.triangle c)

theorem realizes_compare (c : Outer.Rezk X) :
    U.Realizes (U.realizationLabel.seq (arrow (site 4) (U.compare c))) := by
  rw [U.square c]
  exact U.realizes_all

theorem unique_compare (c : Outer.Rezk X) {p : Transform U.realization X}
    (h : U.realizationLabel.seq (arrow (site 4) p) = U.labelling) :
    Fixed U.marks p (U.compare c) :=
  Realization.unique _ (U.targetComplete c) (h.trans (U.square c).symm)

theorem comparison_iff (c : Outer.Rezk X) :
    Pointwise (U.compare c) ↔ U.Universal c :=
  pointwise_iff _ (U.targetComplete c) (U.marked c) (U.square c)

theorem completed_comparison (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) (c : Outer.Rezk X) :
    ∃ (U : Representative X) (p : Transform U.realization X),
      Outer.CompleteSegal U.realization ∧
      U.realizationLabel.seq (arrow (site 4) p) = U.labelling ∧
      Coherent U.model ∧ U.HasTranslations ∧
      U.Realizes (U.realizationLabel.seq (arrow (site 4) p)) ∧
      (Pointwise p ↔ U.Universal c) := by
  let U := build f k
  exact ⟨U,U.compare c,U.complete_realization,U.square c,U.coherent c,
    U.hasTranslations c,U.realizes_compare c,U.comparison_iff c⟩
end
end Representative
end WeakUnits.Rewriting.Construction
