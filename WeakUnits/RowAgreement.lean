module
public import WeakUnits.NamedPair

@[expose] public section

/-! # The comparison on rectangles is exact in outer degrees zero and one -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Row (boxes)

variable {P : Space W.step}

variable (a : ArrowData P R) (o : Map (P.obj (pt C)) (discrete I)) (l : Aligned B a o)

theorem exact_zero (t : C.Obj) (z : (P.obj (block 0 t)).obj n) :
    ((Ran.eta R).val (0,t)).app ((a.val (0,t)).app z) =
      ((ε (Ran.replace R)).val (0,t)).app
        ((Short.send (pair B a o l) (block 0 t) (Nat.zero_le _)).app z) := by
  let p := pair B a o l
  let q := (Short.send p (block 0 t) (Nat.zero_le _)).app z
  have d : (Short.send p (pt C) (Nat.zero_le _)).app
      ((takePoint P (block 0 t) (0 : Fin 1)).app z) =
      (takePoint (smaller W R) (block 0 t) (0 : Fin 1)).app q :=
    Short.natural p _ (vertex_mem W _ _) (Nat.zero_le _) z
  erw [Short.zero p] at d
  apply ((replacedObjects B).iso t).one n
  refine (congrArg (B.iso t).to.app ((fixedZero B t).right _)).trans ((l t z).trans ?_)
  exact ((root B).right _).symm.trans ((congrArg (root B).to.app d).trans
    (tag_value B (W := W) t q))

abbrev joinRows := a.seq ((Ran.eta R).pull (mix W))

abbrev counitRows (W : Wide C) (R : Space (lattice C)) :
    ArrowData (smaller W R) (Ran.replace R) :=
  (ε (Ran.replace R)).pull (mix W)

theorem agreement (F : Index V W) :
    Short.Agrees (F := F) (pair B a o l) ((joinRows a).pull (withOrdinal F))
      ((counitRows W R).pull (withOrdinal F)) := by
  intro r b k
  rcases Nat.eq_or_lt_of_le k with e|e
  · subst b
    erw [Short.one (pair B a o l) (F.obj r)]
    exact Map.ext fun z => ((overArrow (replacedObjects B) (F.obj r)).right
      (((Ran.eta R).val (1,F.obj r)).app ((a.val (1,F.obj r)).app z))).symm
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)
  exact Map.ext fun z => exact_zero B a o l (F.obj r) z

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
