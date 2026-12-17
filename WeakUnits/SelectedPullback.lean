module
public import WeakUnits.PositivePullback

@[expose] public section

/-! # The universal property and the lifting test for the comparison on a positive site -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

open Pasting (Simp Map PartialMap TrivialFibration)
variable {W : Wide C} {K : SetPre C} {T : Pre C}

namespace Selection
variable (A : Selection W K) (q : Transform T K.const)

theorem universal {P : Space W} (a : Mor P (restrict W T)) (b : Mor P A.discrete)
    (h : a.seq (arrow W q) = b.seq A.inclusion) :
    ∃ c : Mor P (A.preimage q), c.seq (A.fst q) = a ∧ c.seq (A.snd q) = b ∧
      ∀ d : Mor P (A.preimage q), d.seq (A.fst q) = a → d = c := by
  have eq (x : C.Obj) {n} (t : (P.obj x).obj n) :
      (q.val x).app ((a.val x).app t) = ((b.val x).app t).val :=
    congrArg (fun j => (Mor.val j x).app t) h
  obtain ⟨c,u⟩ := (A.criterion q a).mpr fun x _ t => by rw [eq]; exact ((b.val x).app t).property
  refine ⟨c,u,Mor.ext ?_,fun d e => A.mono q (e.trans u.symm)⟩
  intro x n t
  exact Subtype.ext ((congrArg (q.val x).app (congrArg (fun j => (Mor.val j x).app t) u)).trans
    (eq x t))

end Selection
end Positive
end WeakUnits.Theta
