module
public import WeakUnits.ObjectDescent

@[expose] public section

/-! # Lifting a positive labelling to the space with all objects made discrete -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

theorem all_injective (X : Pre (wreath C)) (n : Nat) :
    Function.Injective (@(all X).app n) := by
  intro a b h
  let u : Arrow 0 n := Arrow.pick 0
  exact ((ob X).constant_zero a).symm.trans (((ob X).constant_natural a u).symm.trans
    ((congrArg ((ob X).act u) h).trans (((ob X).constant_natural b u).trans ((ob X).constant_zero b))))

theorem no_choice {a b : Labels (all X) S n k} (h : a.val = b.val) : a = b := by
  apply Labels.ext h
  exact fun i j => all_injective X n ((a.atTag i j).trans
    ((congrArg (atV X S j).app h).trans (b.atTag i j).symm))

variable {L : SetPre (wreath C)} {R : Wide C} {G : Selection R.step L}
  (p : Mor G.discrete (restrict R.step X))

def lifted : Mor G.discrete (restrict R.step (obj (all X))) where
  val S :=
    { app := fun {n} t =>
        { val := (p.val S).app t
          tag := fun _ j => (atV X S j).app ((p.val S).app (m := 0) t)
          atTag := by
            intro i j
            exact ((atV X S j).natural (Arrow.drop n) _).symm.trans
              (congrArg (atV X S j).app ((p.val S).natural (Arrow.drop n) t).symm) }
      natural := fun u t => no_choice ((p.val S).natural u t) }
  natural f h t := no_choice (p.natural f h t)

theorem projects :
    (lifted p).seq (arrow R.step (forget (all X))) = p := rfl

end Change

end
end Unital

end Positive
end WeakUnits.Theta
