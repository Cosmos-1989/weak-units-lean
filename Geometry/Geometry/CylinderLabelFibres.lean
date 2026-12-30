module
public import Geometry.ExactCylinderLifts
public import Geometry.SupportPullbacks
public import WeakUnits.EnrichedLabelHomotopies
public import WeakUnits.AcyclicResolution

@[expose] public section

/-! # Comparison with the point fibre of restriction on realized spaces of maps -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.FullCylinder
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Disks (globes)
open Cells.Native.Enrichment.Reconstruction.Tracks (homotopies interval relative)
noncomputable section
variable {n : ℕ} {X : Full (theta n)} {P : Positive.Space (site n)}
    (A : Marking (globes n) P) (k : Complete X)
    (p : Mor P (restrict (site n) (read X))) (h : (A.valid (read X)).has p.plain)

abbrev project (X : Full (theta n)) :=
  Realization.test A (label A) (labelled A) (read X)

def lifts := (Pasting.Arc.fibre (project A X) ⟨p.plain,h⟩).toSimp

def lift_homeomorphism : Geometry.space (lifts A p h) ≃ₜ
    (Geometry.realize (project A X) ⁻¹' {vertex (A.valid (read X)).toSimp ⟨p.plain,h⟩}) :=
  SupportChart.fibre (project A X) ⟨p.plain,h⟩

def paths (f g : completed A ⟶ X) :=
  homotopies A (label A) (labelled A) (readMap f) (readMap g)

include k

theorem acyclic : Pasting.Fillers.Acyclic (lifts A p h) :=
  Pasting.Fillers.acyclic_fibre (lifting A _ ((complete_iff _).mp k)) _

theorem contractible :
    ContractibleSpace (Geometry.realize (project A X) ⁻¹' {vertex (A.valid (read X)).toSimp ⟨p.plain,h⟩}) :=
  (lift_homeomorphism A p h).contractibleSpace_iff.mp (acyclic_space (acyclic A k p h))

theorem fixed_paths {f g : completed A ⟶ X} (l : Extends A p f) (r : Extends A p g) :
    component f = component g ∧ ContractibleSpace (Geometry.space (paths A f g)) := by
  have t : Pasting.TrivialFibration (project A X) := lifting A _ ((complete_iff _).mp k)
  unfold Extends at l r
  have e := l.trans r.symm
  exact ⟨same.mpr (Theta.Direct.Interval.related (interval A _ _ _ _ t e)),
    acyclic_space (relative A _ _ _ _ t e)⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.FullCylinder
