module
public import WeakUnits.SelectedPlanes
public import WeakUnits.ClosedFibres

@[expose] public section

/-! # Iterated fibre coordinates of two- and three-cells -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

noncomputable abbrev H₁ := homs (C := theta 3) D.nerve
noncomputable abbrev H₂ := homs (C := theta 2) D.H₁
noncomputable abbrev H₃ := homs (C := theta 1) D.H₂
noncomputable abbrev H₄ := homs (C := theta 0) D.H₃

theorem closed₁ (b : Pair C) : Closed (D.forgetEndpoints b) :=
  (Closed.identity (C := wreath (theta 3)) D.nerve).inner
    (D.points.val b.wall b.src) (D.points.val b.wall b.tgt)

noncomputable def forgetPaths (a : D.Boundary) : NatMap (D.planes.nerve a) D.H₂ :=
  Closed.includeHom (C := theta 2) (D.forgetEndpoints a.wall) (D.path (D.left a)) (D.path (D.right a))

theorem closed₂ (a : D.Boundary) : Closed (D.forgetPaths a) :=
  Closed.inner (C := theta 2) (D.closed₁ a.wall) _ _

noncomputable abbrev Shell := D.diagrams.layer.Ends

def frontGrid (a : D.Shell) : D.Diagram a.wall := a.src
def backGrid (a : D.Shell) : D.Diagram a.wall := a.tgt

def edgeGrid (a : D.Shell) (e : Bool) : D.Diagram a.wall :=
  if e then D.backGrid a else D.frontGrid a

noncomputable def forgetGrids (a : D.Shell) : NatMap (D.volumes.nerve a) D.H₃ :=
  Closed.includeHom (C := theta 1) (D.forgetPaths a.wall)
    (D.grid (D.frontGrid a)) (D.grid (D.backGrid a))

theorem closed₃ (a : D.Shell) : Closed (D.forgetGrids a) :=
  Closed.inner (C := theta 1) (D.closed₂ a.wall) _ _

theorem face₃_false : faces₃.face false =
    up (C := theta 3) (up (C := theta 2) (Strings.source (theta 1).pt)) :=
  Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

theorem face₃_true : faces₃.face true =
    up (C := theta 3) (up (C := theta 2) (Strings.target (theta 1).pt)) :=
  Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

noncomputable def volume {a : D.Shell} (p : D.volumes.vertices.X a) : D.nerve.obj disk₃ :=
  (D.forgetGrids a).app (x := (theta 1).pt) p

theorem volume_injective (a) : Function.Injective (D.volume (a := a)) :=
  (D.closed₃ a).one _

theorem volume_face {a} (p : D.volumes.vertices.X a) (e : Bool) :
    D.nerve.res (faces₃.face e) (D.volume p) = D.include₂.app (x := disk₂) (D.edgeGrid a e).grid := by
  have t := Closed.sides (C := theta 1) (x := (theta 1).pt)
    (f := D.forgetPaths a.wall) (a := D.grid (D.frontGrid a)) (b := D.grid (D.backGrid a)) p
  cases e
  · rw [face₃_false]
    exact t.1
  rw [face₃_true]
  exact t.2

theorem volume_onto (a) (t : D.nerve.obj disk₃)
    (h : ∀ e, D.nerve.res (faces₃.face e) t = D.include₂.app (x := disk₂) (D.edgeGrid a e).grid) :
    ∃ p : D.volumes.vertices.X a, D.volume p = t := by
  have l := h false
  have r := h true
  rw [face₃_false] at l
  rw [face₃_true] at r
  exact Closed.hom_onto (C := theta 1) (x := (theta 1).pt)
    (a := D.grid (D.frontGrid a)) (b := D.grid (D.backGrid a)) (t := t) (D.closed₂ a.wall) l r

end Ambient
end WeakUnits.Rewriting.Computad
