module
public import WeakUnits.DiscretizedArrows

@[expose] public section

/-! # Detection on each hom and naturality of the top cell bijections -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Recursive.Essential (DK transport detect)
open Theta.Positive.Rect.Multi (Fold TopHoms)
open Pasting (HEquiv)

theorem OverMap.preserves {Z W : Space.{0} m} {h : Homs X m Z} {i : Homs Y m W} {f : Hom X Y}
    {g : Hom Z W} (v : OverMap f h i g) (w : DK f) : DK g := by
  induction v with
  | root => exact w
  | @step _ _ _ _ _ _ _ a b e ih =>
    subst b
    exact ih.2 a

theorem Arrow.detects {p : Link U X} {r : Link V Y} {q : Transform U V} {f : Hom X Y}
    (s : Arrow p r q f) (k : Fold n U) (t : Fold n V) (a : TopHoms U) (b : TopHoms V) :
    DK f ↔ ∀ i, HEquiv (q.val i) :=
  (transport (f := mapD s.row) f p.name r.name p.iso r.iso s.setMap).symm.trans
    ((detect _).symm.trans ⟨Square.reflect s.gridMap k t a b,
      Square.dk s.gridMap k.injective t.injective⟩)

variable {S T : Pre (grid 0)} {A B : Space.{0} 0}
    {l : Link S A} {r : Link T B} {q : Transform S T} {g : Hom A B}

theorem Arrow.cells (s : Arrow l r q g) (x : (S.obj ()).obj 0) :
    g.app (l.cell x) = r.cell ((q.val ()).app x) := by
  let z := (l.chart.simp ()).inv.app x
  have e : (r.chart.simp ()).to.app (s.row.app (p := ()) (k := 0) z) =
      (q.val ()).app x :=
    (s.gridMap (show Obj l.row from z)).trans
      (congrArg (q.val ()).app ((l.chart.simp ()).right x))
  exact (s.setMap (dobj l.row z)).trans
    (congrArg (fun v : Obj r.row => r.name.app (dobj r.row v))
      (((r.chart.simp ()).left _).symm.trans (congrArg (r.chart.simp ()).inv.app e)))

theorem Arrow.classes (s : Arrow l r q g) (x : Obj A) :
    r.component (g.app x) = (q.val ()).components (l.component x) := by
  obtain ⟨x,rfl⟩ := l.hits x
  exact (congrArg r.component (s.cells x)).trans ((r.class_cell _).trans
    (congrArg (q.val ()).components (l.class_cell x).symm))

end
end WeakUnits.Tamsamani.Fibres
