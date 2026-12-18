module
public import WeakUnits.AmbientComposition
public import WeakUnits.ChosenGridMap

@[expose] public section

/-! # The selected Θ nerve of a transfer on all positive diagrams -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

open Cells
namespace Ambient
variable {U : Ambient C} {V : Ambient D} {W : Ambient E} {x : (theta 4).Obj}

namespace Transfer
variable (h : Transfer U V) (k : Transfer V W)

open Family

theorem onVolumes : h.volumes.Carries U.good₃ V.good₃ :=
  h.volumes.selected U.select₃ V.select₃ h.three (fun _ _ => rfl) (by decide)
    (P := U.good₄) (Q := V.good₄) (fun _ _ => trivial)

theorem onPlanes : h.planes.Carries U.good₂ V.good₂ :=
  h.planes.selected U.select₂ V.select₂ h.two h.grid_eq (by decide)
    (P := U.good₃) (Q := V.good₃) h.onVolumes

theorem onLines : h.lines.Carries U.good₁ V.good₁ :=
  h.lines.selected U.select₁ V.select₁ h.one h.word_eq (by decide)
    (P := U.good₂) (Q := V.good₂) h.onPlanes

theorem onGrids : h.base.Carries U.good₀ V.good₀ :=
  h.base.selected U.select₀ V.select₀ (onObjects h.gen.obj) (fun _ => h.point_map) (by decide)
    (P := U.good₁) (Q := V.good₁) h.onLines

theorem admissible (t : U.nerve.obj x) (g : U.admissible t) :
    V.admissible (h.map.app t) := h.onGrids (a := PUnit.unit) t g
end Transfer
end Ambient
end
end WeakUnits.Rewriting.Computad
