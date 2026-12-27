module
public import WeakUnits.EquivalenceDiagram
public import WeakUnits.StringSaturation
public import WeakUnits.SpineEquivalence

@[expose] public section

/-! # The spine square for a slotwise transformation of two wreath shapes -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

variable {C D : Cat} {F G H : Theta.Fun C D}

open Boundary (graph)
open Pasting (StringDiagram)
variable (a : Direction F G) (T : Pre (wreath D)) (S : Shape C)

theorem suspended (x : C.Obj) : a.lifted (susp x) = up (a.val x) := by
  refine Hom.ext rfl ?_
  intro i j h v
  obtain rfl := cross_id h
  rfl

theorem at_column (i : Fin S.len) :
    mul (column (F.onShape S) i) (a.lifted S) =
      mul (up (a.val (S.slot i))) (column (G.onShape S) i) := by
  refine Eq.trans ?_ (up_column (X := G.onShape S) i (a.val (S.slot i))).symm
  refine Hom.ext rfl ?_
  intro j k h l
  obtain rfl := edge_unique i l
  exact (component (column (F.onShape S) i) (a.lifted S) j i i l (self i) h).trans
    (D.left _)

def rows : StringDiagram.Hom (graph T (G.onShape S)) (graph T (F.onShape S)) where
  base := Pasting.identity _
  arrow i := T.act (up (a.val (S.slot i)))
  left _ x := (T.comp _ _ x).trans
    (congrArg (fun f => (T.act f).app x) (point_one rfl))
  right _ x := (T.comp _ _ x).trans
    (congrArg (fun f => (T.act f).app x) (point_one rfl))

variable {W : Wide D} {Z : Simp} (A : Boundary (restrict W.step T) Z)

def read (R : Shape D) := (A.spine R).map.thenMap (A.strings R).to

theorem read_eq {m} (t : (T.obj (G.onShape S)).obj m) :
    ((rows a T S).map).app ((read T A (G.onShape S)).app t) =
      (read T A (F.onShape S)).app ((T.act (a.lifted S)).app t) := by
  apply StringDiagram.Entry.ext
  · intro i
    exact ((T.comp (vertex (F.onShape S) i.val (Nat.le_of_lt_succ i.isLt)) (a.lifted S) t).trans
      (congrArg (fun f => (T.act f).app t) (point_one (q := vertex (G.onShape S) i.val (Nat.le_of_lt_succ i.isLt)) rfl))).symm
  intro i
  exact (T.comp (up (a.val (S.slot i))) (column (G.onShape S) i) t).trans
    ((congrArg (fun f => (T.act f).app t) (at_column a S i).symm).trans
      (T.comp _ _ t).symm)

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
