module
public import WeakUnits.FreeFolds

@[expose] public section

/-! # The component formula for any specified map of labelled shapes -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

namespace PlaneLabels
variable {X} {x : X.Arrow₂}

abbrev readCell (p : Fibre X.nerve₂ x) := Computad.PlanarFibre.erase (X.interpret₂ p)

theorem action (p q : Fibre X.nerve₂ x) (f : (theta 2).hom p.shape q.shape) :
    (Support.thetaSystem 2).active f ∧ X.nerve₂.res f q.label = p.label ↔
      ∃ e : Column.Refines (readCell p).base (readCell q).base, ∃ d : Over.Maps (readCell p) (readCell q) e,
        Over.lift d = f ∧ (planeAssembly (X.read₂ x).principal.val).Counts
          (attached₂ (rules X.newPos))
          (b := (readCell p).base) (c := (readCell q).base)
          (readCell p).columns (readCell q).columns e d :=
  (and_congr Iff.rfl (Fibre.commutes X.present₂.iso f p.label q.label).symm).trans
    (Computad.PlanarFibre.active_iff_counts (X.interpret₂ p) (X.interpret₂ q) f)

end PlaneLabels

namespace VolumeLabels
open Strict3.Presentation
variable {X} {x : X.Arrow₃}

abbrev readCell (p : Fibre X.nerve₃ x) := Computad.SpatialFibre.erase (X.interpret₃ p)

theorem action (p q : Fibre X.nerve₃ x) (f : (theta 3).hom p.shape q.shape) :
    (Support.thetaSystem 3).active f ∧ X.nerve₃.res f q.label = p.label ↔
      ∃ e : (readCell p).base.Refines (readCell q).base, ∃ d : Maps (readCell p) (readCell q) e,
        Roof.rise d = f ∧ (spaceAssembly (X.read₃ x).principal.val).Counts
          (attached₃ (volume (C := stageTwo X.newPos) X.newAdm))
          (b := (readCell p).base) (c := (readCell q).base)
          (readCell p).columns (readCell q).columns e d :=
  (and_congr Iff.rfl (Fibre.commutes X.present₃.iso f p.label q.label).symm).trans
    (Computad.SpatialFibre.active_iff_counts (X.interpret₃ p) (X.interpret₃ q) f)

end VolumeLabels

end FreeTower

end
end WeakUnits.Rewriting
