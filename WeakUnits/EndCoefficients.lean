module
public import WeakUnits.InvariantEnd
public import WeakUnits.EndRestrictionLaws
public import WeakUnits.FunctionHomotopy
public import WeakUnits.EndKan

@[expose] public section

/-! # Changing coefficients and source diagrams in a coherent mapping space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

open Pasting (HEquiv KanObject)
variable {A B : Space V}

theorem post_equiv (P : Space W) {b : Mor Q R} (h : b.Weak)
    (k : ∀ x, KanObject (Q.obj x)) (l : ∀ x, KanObject (R.obj x)) :
    HEquiv (into P b).induce :=
  (into P b).equiv (fun i _ => Pasting.Functions.object (k i))
    (fun i _ => Pasting.Functions.object (l i)) (fun i _ => Pasting.Functions.post_equiv _ (h i))

theorem pre_equiv {a : Mor P Q} (h : a.Weak) (l : ∀ x, KanObject (R.obj x)) :
    HEquiv (contramap a R).induce :=
  (contramap a R).equiv (fun i _ => Pasting.Functions.object (l i))
    (fun i _ => Pasting.Functions.object (l i)) (fun _ j => Pasting.Functions.equiv (h j) _)

variable (F : Index V W) (p : Mor A (P.pull F))

def probe (Q : Space W) : Map (derived P Q) (derived A (Q.pull F)) :=
  (res F P Q).thenMap (contramap p (Q.pull F)).induce

theorem probe_eval (r : (derived P Q).obj n) (q : Strand V m) (u : Arrow m n)
    (v : (A.obj q.last).obj m) :
    eval ((probe F p Q).app r) q u v =
      eval r (q.post (parameters F)) u ((p.val q.last).app v) :=
  eval_res F r q u _

theorem coeff (b : Mor Q R) (r : (derived P Q).obj n) :
    (into A (b.pull F)).induce.app ((probe F p Q).app r) =
      (probe F p R).app ((into P b).induce.app r) := by
  apply by_eval
  intro m q u v
  exact (congrArg (b.val _).app (probe_eval F p r q u v)).trans
    (probe_eval F p ((into P b).induce.app r) q u v).symm

theorem change_source {p' : Mor B (R.pull F)} {a : Mor P R} {b : Mor B A}
    (e : b.seq (p.seq (a.pull F)) = p') (r : (derived R Q).obj n) :
    (contramap b (Q.pull F)).induce.app ((probe F p Q).app ((contramap a Q).induce.app r)) =
      (probe F p' Q).app r := by
  subst p'
  apply by_eval
  intro m q u v
  exact (probe_eval F p ((contramap a Q).induce.app r) q u ((b.val _).app v)).trans
    (probe_eval F (b.seq (p.seq (a.pull F))) r q u v).symm

end Ran
end Positive
end WeakUnits.Theta
