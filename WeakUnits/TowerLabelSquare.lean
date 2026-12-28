module
public import WeakUnits.TowerRecognition
public import WeakUnits.CellEquivalence

@[expose] public section

/-! # Strict substitution in a labelled diagram and in its iterated hom objects -/

namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower.Coord (name head)
open Labels.Joint (individual)
open Outer.DK (onHomAt sends)
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w} {f : FaceMap S T}

/-- A comparison over a strict map on the original names. -/
structure LabelSquare {U : Tower w S n} {V : Tower w T n} (p : Tower.Strict f U V)
    {Y : B → Pre (theta n)} {Z : C → Pre (theta n)} (q : Family U Y) (r : Family V Z) where
  app : ∀ a, Transform (Y a) (Z (f.map a))
  commutes : ∀ a, (q a).seq (arrow (site n) (app a)) = (p.onNerve.mor a).seq (r _)

namespace LabelSquare
section
variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : C → Pre (theta n)} {q : Family U Y} {r : Family V Z}
    (g : LabelSquare p q r)

theorem cells (a : B) (x : U.layer.X a) :
    ((g.app a).val (theta n).pt).app (((q a).val (theta n).pt).app (m := 0) (name U x)) =
      ((r (f.map a)).val (theta n).pt).app (m := 0) (name V ((head p).val a x)) := by
  have e := congrArg (fun t : Mor (U.nerve a) (restrict (site n) (Z (f.map a))) =>
    (t.val (theta n).pt).app (m := 0) (name U x)) (g.commutes a)
  exact e.trans (congrArg (((r (f.map a)).val (theta n).pt).app (m := 0))
    (Tower.Coord.natural p x))

end
variable {A : Layer S} {D : Layer T} {h : d < w}
    {U : Tower w A.next n} {V : Tower w D.next n} {l : Step f A D} {p : Tower.Strict l.next U V}
    {Y : B → Pre (theta (n+1))} {Z : C → Pre (theta (n+1))}
    {q : Family (.step h A U) Y} {r : Family (.step h D V) Z}
    (g : LabelSquare (.step l p) q r)

theorem points {a} (x : A.X a) :
    sends (C := theta n) (g.app a) (Labels.point (q a) x) =
      Labels.point (r (f.map a)) (l.val a x) :=
  g.cells a x

/-- Pass to each prescribed pair, keeping the two endpoints as named. -/
def next : LabelSquare p (individual q) (individual r) where
  app b := onHomAt (g.app b.wall) (g.points b.src) (g.points b.tgt)
  commutes b := by
    apply Mor.ext
    intro t m u
    have e := congrArg (fun v : Mor ((Tower.step h A U).nerve b.wall)
        (restrict (site (n+1)) (Z (f.map b.wall))) =>
      (v.val (susp t)).app (m := m) (String.bead (N := U.system) (b := b) (x := t) u))
      (g.commutes b.wall)
    exact Subtype.ext (e.trans (congrArg (((r _).val (susp t)).app (m := m))
      (String.bead_map p.onNerve (x := t) (b := b) u)))

end LabelSquare

end
end WeakUnits.Cells.Native.Recognition
