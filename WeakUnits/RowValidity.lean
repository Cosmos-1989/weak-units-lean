module
public import WeakUnits.RowMarks

@[expose] public section

/-! # Passing the simultaneous inner unit tests in every row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Boundary (Good under closed)
open Outer (Total CompleteSegal)
open Pasting.Over.Fields (Record)
variable {X T : Pre (wreath C)} {S : Support C} {Z : Simp}
    {A : Boundary (restrict W.step T) Z}

open Disks (globes)
open Boundary (Marked column_mem)
variable {D X T : Pre (theta (n+1))} {P : Space (site (n+1))}
    {A : Marking (globes (n+1)) P}
    {Y : Pre (theta n)} {Q : Space (site n)}
    {B : Marking (globes n) Q} {i j : Nat}

variable {b : Mor Q (horizontal P i)}

theorem column_test (z : Columns A B b) (k : CompleteSegal T)
    (r : (P.maps (restrict (site (n+1)) T)).obj m) (e : (A.valid T).has r) :
    (B.valid (model k i)).has ((b.into _).app
      (((arrow (site n) (toModel k i)).out _).app ((onRow i P T).app r))) := by
  intro j t h
  let x := (globes n).upper j
  let y := block i x
  let v := (Q.obj x).constant t m
  let u := (b.val x).app v
  apply model_marks k (i := i) (j := j) ((r.val y).app (m := m) (u,Arrow.ident m))
  intro s
  let f := column y s
  let g := column_mem (site n) y s
  have d : (P.act f g).app u = (P.obj (susp x)).constant
      ((P.act f g).app ((b.val x).app t)) m :=
    (congrArg (P.act f g).app ((b.val x).natural (Arrow.drop m) t)).trans
      ((P.act f g).natural (Arrow.drop m) _)
  have w : (T.act f).app ((r.val y).app (m := m) (u,Arrow.ident m)) =
      (r.val (susp x)).app (m := m)
        ((P.obj (susp x)).constant ((P.act f g).app ((b.val x).app t)) m,Arrow.ident m) :=
    (r.natural f g (u,Arrow.ident m)).symm.trans
      (congrArg (fun a => (r.val (susp x)).app (m := m) (a,Arrow.ident m)) d)
  exact (congrArg (Marked T j.succ) w).mpr (e _ _ (z j t h s))
end

end Row
end Positive
end WeakUnits.Theta
