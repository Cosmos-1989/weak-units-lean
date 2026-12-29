module
public import WeakUnits.StringInitialVertex

@[expose] public section

/-! # Every vertex and every edge of a composable string has a common label -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)
namespace Outer
open Prolong (graph read Segal)
open Prolong.Full (rows)
open Pasting (StringDiagram)
variable {T U : Pre (delta C)} (p : Family T S)

theorem split_vertex (x : C.Obj) (i : Fin (n+1)) :
    (delta C).mul (x := (0,x)) (y := (n,x)) (z := (0,x))
      (Arrow.pick i,C.unit x) (Arrow.drop n,C.unit x) = (delta C).unit (0,x) :=
  Prod.ext Arrow.zero (C.left _)

include p in
theorem vertex_kan (x : C.Obj) (i : Fin (n+1)) :
    KanFibration (Prolong.vread (rows T) x i) :=
  p.action (x := (0,x)) (y := (n,x)) (Arrow.pick i,C.unit x) (Arrow.drop n,C.unit x)
    (split_vertex x i)

def label (n : Nat) (x : C.Obj) :
    Map (graph (rows T) n x).strings S :=
  ((graph (rows T) n x).vertex 0).thenMap (p.proj.val (0,x))

theorem label_kan (n : Nat) (x : C.Obj) : KanFibration (label p n x) :=
  Bar.Diagram.NatMap.kan_seq (first_kan (P := graph (rows T) n x)
    (fun _ => vertex_kan p x (0 : Fin 2))) (p.kan (0,x))

theorem at_vertex (i : Fin (n+1)) (t : (T.obj (n,x)).obj m) :
    (p.proj.val (0,x)).app ((Prolong.vread (rows T) x i).app t) =
      (p.proj.val (n,x)).app t :=
  p.proj.natural (x := (0,x)) (y := (n,x)) (Arrow.pick i,C.unit x) t

variable (t : (graph (rows T) n x).Entry m)

theorem at_source (i : Fin n) :
    (p.proj.val (0,x)).app (t.vertex i.castSucc) = (p.proj.val (1,x)).app (t.column i) :=
  (congrArg (p.proj.val (0,x)).app (t.left i).symm).trans
    (at_vertex p (x := x) 0 (t.column i))

theorem at_target (i : Fin n) :
    (p.proj.val (0,x)).app (t.vertex i.succ) = (p.proj.val (1,x)).app (t.column i) :=
  (congrArg (p.proj.val (0,x)).app (t.right i).symm).trans
    (at_vertex p (x := x) 1 (t.column i))

theorem same_label (i : Fin (n+1)) :
    (p.proj.val (0,x)).app (t.vertex i) = (label p n x).app t := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (at_target p t i).trans ((at_source p t i).symm.trans ih)

theorem edge_label (i : Fin n) :
    (p.proj.val (1,x)).app (t.column i) = (label p n x).app t :=
  (at_source p t i).symm.trans (same_label p t _)

end Outer
end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
