module
public import WeakUnits.IteratedRestriction

@[expose] public section

/-! # Evaluating a coherent map on the diagonal and on a row -/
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

open Pasting (Degeneracy.inject)
variable (F : Index V W) (f : Mor Y (A.pull (expand F))) (B : Space (inj W))

theorem uncurried :
    (comparison F f B).induce.thenMap (fubini Y (B.pull (expand F))).inv =
      (fubini A B).inv.thenMap (change F f B) := by
  apply Pasting.Map.ext
  intro n r
  apply Bifunctor.Family.ext
  intro m p u _
  refine (item F f B (Bifunctor.Fubini.left (p.post (separate V))).first (Bifunctor.Fubini.left (p.post (separate V))).last
    (r.val (Bifunctor.Fubini.left (p.post (separate V))) u trivial) (Bifunctor.Fubini.right (p.post (separate V))) (Arrow.ident m)).trans ?_
  exact congrArg (fun z => ((Ran.contramap f (B.pull (expand F))).on p).app z)
    (Ran.res_item (expand F) ((fubini A B).inv.app r) p u).symm

theorem commutes (r : (Ran.derived A B).obj n) :
    (comparison F f B).induce.app ((fubini A B).to.app r) =
      (fubini Y (B.pull (expand F))).to.app ((change F f B).app r) := by
  let s := fubini Y (B.pull (expand F))
  refine (s.right _).symm.trans (congrArg s.to.app ?_)
  exact (congrArg (fun h => Map.app h ((fubini A B).to.app r)) (uncurried F f B)).trans
    (congrArg (change F f B).app ((fubini A B).left r))

theorem diagonal (r : (Ran.derived A B).obj n) (i : Nat) :
    (Bifunctor.diagonal (iter A B) i).app ((fubini A B).to.app r) =
      (Ran.res (row W i) A B).app r := by
  apply Bifunctor.Family.ext
  intro m p u _
  refine Eq.trans ?_ (Ran.res_item (row W i) r p u).symm
  exact (Ran.mapping A B).unit (r.val (p.post (Ran.parameters (row W i))) u trivial)

end Row
end Positive
end WeakUnits.Theta
