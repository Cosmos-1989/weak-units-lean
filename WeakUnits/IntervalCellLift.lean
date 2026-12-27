module
public import WeakUnits.PartialPrisms

@[expose] public section

/-! # Attaching a prism cell with a prescribed wall and a marked switching edge -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T} {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

theorem read_action (f : Hom (tensor m T) Z) (a : Delta n m) (x : T.pt () k) :
    (act Z a).app ((Rows.sample f).app x) = f.app (p := key n) (k := k) (a,x) :=
  (f.nat (op a) (Delta.ident k) (Delta.ident m,x)).symm.trans
    (congrArg f.app (Prod.ext rfl (T.ident _)))

theorem cell_weak (e : Good u₀) (i : Fin (m+1)) :
    Lands (weakEdge i Z) (Rows.sample ((piece i V.obj).comp u₀)) := by
  intro p k x
  let f := (piece i V.obj).comp u₀
  let y := V.obj.res (p := ()) () (Delta.point 0) x
  have h : Weak Z (f.app (p := edge) (k := 0) (Repeat.cross i,y)) := by
    change Weak Z (u₀.app (p := edge) (k := 0)
      ((Repeat.cross i).comp (tickAt i),(Repeat.cross i).comp (dup i),y))
    rw [tick_cross,dup_cross]
    exact e _ _
  have w := (congrArg (atVertex Z (0 : Fin (k+1))) (read_action f (Repeat.cross i) x)).trans
    (f.nat (Op.ident edge) (Delta.point 0) (Repeat.cross i,x)).symm
  exact (congrArg (Weak Z) w).mpr h

theorem cell (d : CSS.Complete Z) (s : Saturated Z) (g : Patch (i.val+1) u₀ b₀)
    (e : Good u₀) : Nonempty (Cell i g) := by
  let f := (piece i V.obj).comp u₀
  let a := land (Rows.sample f) (cell_weak e i)
  have h : a.comp (forgetEdge i Z) = (incl V).comp (Rows.sample g.front) := by
    apply Hom.ext
    intro p k x
    refine (read_action f (low i) x).trans ?_
    change u₀.app (p := key m) (k := k) ((low i).comp (tickAt i),(low i).comp (dup i),x) = _
    rw [dup_low]
    exact (g.wall (cutAt i) (Delta.ident m) (cut_above i) x).symm
  obtain ⟨w,l,r⟩ := all_lifts (Repeat.trivial i d s) V a (Rows.sample g.front) h
  let v := w.comp (incl (weakEdge i Z))
  refine ⟨⟨Rows.realize v,?_,?_,?_⟩⟩
  · intro n k u x
    exact (congrArg (act Z u).app (congrArg Subtype.val (app_eq l x))).trans (read_action f u x)
  · intro n k u x
    exact (Rows.act_comp Z u (low i) (v.app x)).symm.trans
      ((congrArg (act Z u).app (app_eq r x)).trans (read_action g.front u x))
  intro x
  exact units_iff.mp (w.app x).property

end Tile

end MG

end
end WeakUnits.Rezk.Kan
