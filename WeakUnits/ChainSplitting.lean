module
public import WeakUnits.MarkedChainSegal
public import WeakUnits.OrderedSplits

@[expose] public section

/-! # Splitting the marked chain at its first or last edge -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Blocks.Shear (double)
variable {p q l : Nat}

open Pasting.ComponentsOf (pull)
variable (a : Obj P)

open Pasting.Coordinates (onBase onBase_equiv)

variable {E : Diagram ord} (h : ∀ m, HEquiv (adjacent E m))
include h

theorem front (m : Nat) : HEquiv (joint (forgetFirst E m) (E.res (first m))) := by
  apply HEquiv.cancel_right (onBase_equiv (h m) _)
  have r := (h (m+1)).comp (HEquiv.of_iso (Pasting.Coordinates.first _ m))
  refine (congrArg HEquiv (Map.ext (f := (adjacent E (m+1)).thenMap
    (Pasting.Coordinates.first _ m).to) (g := (joint (forgetFirst E m) (E.res (first m))).thenMap
      (onBase (adjacent E m) _)) ?_)).mp r
  intro n t
  apply Prod.ext
  · funext j
    change (E.res (unitStep j.succ)).app t = _
    rw [show unitStep j.succ = ord.mul (unitStep j) (Blocks.up.val m) from double rfl rfl]
    exact (E.comp _ _ t).symm
  exact congrArg (fun f => (E.res f).app t) (show unitStep (0 : Fin (m+1)) = first m from double rfl rfl)

theorem back (m : Nat) :
    HEquiv (joint (E.res (initial (m+1))) (E.res (last (m+1)))) := by
  apply HEquiv.cancel_right (onBase_equiv (h (m+1)) _)
  have r := (h (m+2)).comp (HEquiv.of_iso (Pasting.Coordinates.last _ (m+1)))
  refine (congrArg HEquiv (Map.ext (f := (adjacent E (m+2)).thenMap
    (Pasting.Coordinates.last _ (m+1)).to) (g := (joint (E.res (initial (m+1))) (E.res (last (m+1)))).thenMap
      (onBase (adjacent E (m+1)) _)) ?_)).mp r
  intro n t
  apply Prod.ext
  · funext j
    change (E.res (unitStep j.castSucc)).app t = _
    rw [show unitStep j.castSucc = ord.mul (unitStep j) (initial (m+1)) from double rfl rfl]
    exact (E.comp _ _ t).symm
  exact congrArg (fun f => (E.res f).app t)
    (show unitStep (Fin.last (m+1)) = last (m+1) from double rfl rfl)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
