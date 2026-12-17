module
public import WeakUnits.SelectedFrame
public import WeakUnits.SelectedSuspension

@[expose] public section

/-! # The positive Θ₄-nerve of the selected nonunital category -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

open Theta.Positive Family

noncomputable def select₀ : Mark D.bottom (objects C.graph.Obj) where
  val := D.points.val _
  one a := D.points.one a
  mul p := False.elim p

noncomputable def select₁ : Mark D.lines D.paths.layer := Mark.fromChoice D.paths
noncomputable def select₂ : Mark D.planes D.diagrams.layer := Mark.fromChoice D.diagrams
noncomputable def select₃ : Mark D.volumes D.changes.layer := Mark.fromChoice D.changes

noncomputable def good₄ : Grids D.top := Grids.all _
noncomputable def good₃ : Grids D.volumes := D.select₃.select D.good₄ (by decide)
noncomputable def good₂ : Grids D.planes := D.select₂.select D.good₃ (by decide)
noncomputable def good₁ : Grids D.lines := D.select₁.select D.good₂ (by decide)
noncomputable def good₀ : Grids D.bottom := D.select₀.select D.good₁ (by decide)

def admissible {x : (theta 4).Obj} (t : D.nerve.obj x) : Prop :=
  D.good₀.has (a := PUnit.unit) (x := x) t

theorem restriction {x y} (f : (theta 4).hom x y) (u : (site 4).has f) (t : D.nerve.obj y)
    (h : D.admissible t) : D.admissible (D.nerve.res f t) :=
  D.good₀.res f t u h

theorem point (v : C.graph.Obj) : D.admissible (x := disk₀) (D.include₀.app (x := disk₀) v) :=
  D.select₀.point D.good₁ (by decide) (a := PUnit.unit) v

theorem fromLines {a : Pair C} {x : (theta 3).Obj} (t : (D.lines.nerve a).obj x)
    (h : D.good₁.has t) : D.admissible (x := susp x) t.val :=
  D.select₀.suspend D.good₁ (by decide) (a := a.wall) (p := a.src) (q := a.tgt) t h

theorem fromPlanes {a : D.Boundary} {x : (theta 2).Obj} (t : (D.planes.nerve a).obj x)
    (h : D.good₂.has t) : D.admissible (x := susp (C := theta 3) (susp x)) t.val.val :=
  D.fromLines (a := a.wall) t.val (D.select₁.suspend D.good₂ (by decide)
    (a := a.wall) (p := a.src) (q := a.tgt) t h)

theorem fromVolumes {a : D.Shell} {x : (theta 1).Obj} (t : (D.volumes.nerve a).obj x)
    (h : D.good₃.has t) :
    D.admissible (x := susp (C := theta 3) (susp (C := theta 2) (susp x))) t.val.val.val :=
  D.fromPlanes (a := a.wall) t.val (D.select₂.suspend D.good₃ (by decide)
    (a := a.wall) (p := a.src) (q := a.tgt) t h)

theorem edge {a : Pair C} (t : Positive a) :
    D.admissible (x := disk₁) (D.include₁.app (x := disk₁) t.path) :=
  D.fromLines (D.path t) (D.select₁.point D.good₂ (by decide) (a := a) t)

theorem plane {a : D.Boundary} (t : D.Diagram a) :
    D.admissible (x := disk₂) (D.include₂.app (x := disk₂) t.grid) :=
  D.fromPlanes (D.grid t) (D.select₂.point D.good₃ (by decide) (a := a) t)

theorem cube {a : D.Shell} (t : D.changes.X a) : D.admissible (x := disk₃) (D.change t) :=
  D.fromVolumes (a := a) (x := (theta 1).pt) t.val (D.select₃.point D.good₄ (by decide) (a := a) t)

theorem tile_mem {a : D.Frame} (t : D.top.vertices.X a) :
    D.admissible (x := (topGlobe 4).obj) (D.tile t) :=
  D.fromVolumes (a := a.wall) (x := susp (C := theta 0) (theta 0).pt) t.val
    (D.select₃.suspend D.good₄ (by decide) (a := a.wall) (p := a.src) (q := a.tgt)
      (x := (theta 0).pt) t trivial)

end Ambient
end WeakUnits.Rewriting.Computad
