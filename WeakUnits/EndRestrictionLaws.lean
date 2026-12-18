module
public import WeakUnits.EndEvaluation

@[expose] public section

/-! # Strict unit and composition laws on coherent mapping spaces -/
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

theorem res_id (P Q : Space W) : res (identical W) P Q = Pasting.identity _ :=
  Pasting.Map.ext fun r => by_eval fun p u t => eval_res (identical W) r p u t

theorem res_comp {E : Cat} {U : Wide E} (F : Index V W) (G : Index U V) (P Q : Space W) :
    (res F P Q).thenMap (res G (P.pull F) (Q.pull F)) = res (G.seq F) P Q := by
  apply Pasting.Map.ext
  intro n r
  apply by_eval
  intro m p u t
  exact (eval_res G ((res F P Q).app r) p u t).trans
    ((eval_res F r (p.post (parameters G)) u t).trans (eval_res (G.seq F) r p u t).symm)

theorem res_source (F : Index V W) (a : Mor P Q) (R : Space W) :
    (contramap a R).induce.thenMap (res F P R) =
      (res F Q R).thenMap (contramap (a.pull F) (R.pull F)).induce := by
  apply Pasting.Map.ext
  intro n r
  apply by_eval
  intro m p u t
  exact (eval_res F ((contramap a R).induce.app r) p u t).trans
    (eval_res F r p u ((a.val _).app t)).symm

theorem res_target (F : Index V W) (P : Space W) (b : Mor Q R) :
    (into P b).induce.thenMap (res F P R) = (res F P Q).thenMap (into (P.pull F) (b.pull F)).induce := by
  apply Pasting.Map.ext
  intro n r
  apply by_eval
  intro m p u t
  exact (eval_res F ((into P b).induce.app r) p u t).trans
    (congrArg (b.val _).app (eval_res F r p u t).symm)

theorem passes {E : Cat} {U : Wide E} (F : Index V W) (G : Index U V) (P Q : Space W)
    (d : Pasting.HEquiv (res (G.seq F) P Q))
    (k : Pasting.HEquiv (res G (P.pull F) (Q.pull F))) :
    Pasting.HEquiv (res F P Q) := by
  apply Pasting.HEquiv.cancel_right k
  rw [res_comp]
  exact d


end Ran
end Positive
end WeakUnits.Theta
