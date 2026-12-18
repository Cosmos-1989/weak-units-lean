module
public import WeakUnits.IdentityDensity
public import WeakUnits.OuterFactor
public import WeakUnits.RowComparison

@[expose] public section

/-! # Rectangular density with all inner operators retained -/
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

open Unital (outer)
variable {X T : Pre (wreath C)} {S : Support C}
noncomputable section

abbrev boxes (W : Wide C) : Index (inj W) W.step := Rect.next (Ran.identical W)

theorem density (h : SegalFibrant S.wreathSystem T) :
    Mor.Weak (Ran.unit (boxes (Wide.all C)) (restrict (outer C) T)) := by
  let g := Boundary.good h (outer C)
  intro R
  exact Ran.forget (dense_next (Boundary.closed (outer C) T) (Ran.identical _) R
    (allPoints R) (g.spinal R) (fun _ _ => g.spinal _) (fun _ => g.endpoints _)
    (fun _ => Boundary.identity_dense _ _))

abbrev rows (W : Wide C) (X : Pre (wreath C)) := (restrict W.step X).pull (boxes W)

def fromOuter (X T : Pre (wreath C)) :=
  Ran.coherent (boxes (Wide.all C)) (restrict (outer C) X) (restrict (outer C) T)

theorem outer_equiv (h : SegalFibrant S.wreathSystem T) (X : Pre (wreath C)) :
    HEquiv (fromOuter X T) :=
  Ran.coherent_equiv _ _ (density h) ((Unital.forms C).restrict_fibrant h.injective)
    (fun _ => object_kan h.injective _)

end

end Row
end Positive
end WeakUnits.Theta
