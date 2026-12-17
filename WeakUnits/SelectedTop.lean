module
public import WeakUnits.SelectedVolumes

@[expose] public section

/-! # All four-cells over each selected pair of three-cells -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

theorem face₄_false : (topRim 3).face false =
    up (C := theta 3) (up (C := theta 2) (up (C := theta 1) (Strings.source (theta 0).pt))) :=
  Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ =>
    point_one rfl)))

theorem face₄_true : (topRim 3).face true =
    up (C := theta 3) (up (C := theta 2) (up (C := theta 1) (Strings.target (theta 0).pt))) :=
  Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ =>
    point_one rfl)))

theorem tile_face {a : D.Frame} (p : D.top.vertices.X a) (e) :
    D.nerve.res ((topRim 3).face e) (D.tile p) = D.change (D.flank a e) := by
  have t := Closed.sides (C := theta 0) (x := (theta 0).pt)
    (f := D.forgetGrids a.wall) (a := D.changes.val _ a.src) (b := D.changes.val _ a.tgt) p
  cases e
  · rw [face₄_false]
    exact t.1
  rw [face₄_true]
  exact t.2

theorem tile_onto (a : D.Frame) (t : D.nerve.obj (topGlobe 4).obj)
    (h : ∀ e, D.nerve.res ((topRim 3).face e) t = D.change (D.flank a e)) :
    ∃ p : D.top.vertices.X a, D.tile p = t := by
  have l := h false
  have r := h true
  rw [face₄_false] at l
  rw [face₄_true] at r
  exact Closed.hom_onto (C := theta 0) (x := (theta 0).pt)
    (a := D.changes.val _ a.src) (b := D.changes.val _ a.tgt) (t := t) (D.closed₃ a.wall) l r

theorem parallel (a : D.Frame) {x : (theta 4).Obj} (f : (theta 4).hom x disk₃)
    (h : ¬ (Support.thetaSystem 4).active f) :
    D.nerve.res f (D.change (D.flank a false)) = D.nerve.res f (D.change (D.flank a true)) := by
  obtain ⟨e,g,rfl⟩ := faces₃.cover f h
  rw [← D.nerve.comp,← D.nerve.comp,D.change_face,D.change_face]

noncomputable def lowerCell {a : D.Shell} (t : D.changes.X a) : C.Globe₃ :=
  (D.surj (D.change t)).choose

theorem lower_spec {a : D.Shell} (t : D.changes.X a) :
    D.include₃.app (x := disk₃) (D.lowerCell t) = D.change t :=
  (D.surj (D.change t)).choose_spec

theorem lower_mono {a} : Function.Injective (D.lowerCell (a := a)) :=
  fun p q h => D.change_injective a ((D.lower_spec p).symm.trans
    ((congrArg D.include₃.app h).trans (D.lower_spec q)))

end Ambient
end WeakUnits.Rewriting.Computad
