module
public import WeakUnits.LabelledRows

@[expose] public section

/-! # Comparison of the fixed hom spaces with the arrow fibres of the original rectangle -/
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

variable (a b : Obj (rectified R))

abbrev room (t : C.Obj) := atNodes (rectified R) (susp t) (pair a b)
abbrev sourceRoom (t : C.Obj) := band B t (name B a) (name B b)

theorem pin_iff (t : C.Obj) (i : Fin 2) (x : (R.obj (1,t)).obj n)
    (z : Obj (rectified R)) :
    (node (rectified R) (susp t) i).app (((arrowMap B).val t).app x) =
      ((rectified R).obj (pt C)).constant z n ↔ (atEnd B t i).app x = name B z := by
  have e := (root B).to.natural (Arrow.drop n) z
  exact ⟨fun h => (names B t i x).symm.trans ((congrArg (root B).to.app h).trans e),
    fun h => (root B).one _ ((names B t i x).trans (h.trans e.symm))⟩

theorem name_iff (t : C.Obj) (x : (R.obj (1,t)).obj n) :
    (room a b t).has (((arrowMap B).val t).app x) ↔ (sourceRoom B a b t).has x :=
  ⟨fun h => ⟨(pin_iff B t 0 x a).mp (congrFun h 0),(pin_iff B t 1 x b).mp (congrFun h 1)⟩,
    fun h => funext (pair_cases ((pin_iff B t 0 x a).mpr h.1) ((pin_iff B t 1 x b).mpr h.2))⟩

def toRoom (t : C.Obj) : Map (sourceRoom B a b t).toSimp (Room (rectified R) t a b) :=
  cut (S := sourceRoom B a b t) (T := room a b t) ((arrowMap B).val t)
    (fun e => (name_iff B a b t _).mpr e)

theorem toRoom_equiv (t : C.Obj) : HEquiv (toRoom B a b t) :=
  Pasting.ComponentsOf.equiv (arrow_equiv B t) (band_closed B t _ _)
    (fixed_closed (separated_of_iso (root B)) _) (name_iff B a b t)

theorem pinned {t : C.Obj} (f : Map K (sourceRoom B a b t).toSimp) :
    (f.thenMap (sourceRoom B a b t).incl).thenMap ((arrowMap B).val t) =
      forget (f.thenMap (toRoom B a b t)) := rfl

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
