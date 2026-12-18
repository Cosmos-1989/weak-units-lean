module
public import WeakUnits.MarkedTable

@[expose] public section

/-! # Realization of a single link and product of the comparison maps -/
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

namespace Tables
open Pasting (discrete)
open Row (ord)
open Unital.Ordinal (Vtx atVertex)
open Unital.Extension.Pin (unitStep pair_cases)
variable {I : Type}

open Assembly (prod productMarks fullProd productMap proj gather stable)
open Assembly.Sums (disc)
open Disks (globes)
open Realization (insert realize send Pointwise)
variable {J : Type} {P : J → Space (site n)} (A : ∀ j, Marking (globes n) (P j))
  (q : I → I → J)

def ProductCompatible : Prop := stable A (fun i => insert (A i))

def matched (z : Names I a) : Transform (realize (flags A q z))
    (fullProd (fun j => realize (A (entry q z j)))) :=
  gather (fun j => send (position A q z j))

theorem matched_insert (z : Names I a) :
    (insert (flags A q z)).seq (arrow (site n) (matched A q z)) =
      productMap (fun j => insert (A (entry q z j))) := by
  apply Mor.ext
  intro t m x
  apply funext
  intro j
  exact congrArg (fun g => (Mor.val g t).app (m := m) x)
    (Realization.natural (position A q z j))

theorem matched_equiv (k : ProductCompatible A) (z : Names I a) :
    Pointwise (matched A q z) := by
  obtain ⟨h,w⟩ := k (Fin a) (entry q z)
  exact (Realization.pointwise_iff (flags A q z)
    (Assembly.complete fun j => Realization.complete (A (entry q z j))) h
    (matched_insert A q z)).mpr w

theorem one_diag (z : Names I 1) :
    (oneLink A q z).seq (diagonal A q z) = Marking.Hom.unit _ := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro x m t
  apply funext
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem diag_one (z : Names I 1) :
    (diagonal A q z).seq (oneLink A q z) = Marking.Hom.unit _ := rfl

def linkIso (z : Names I 1) (t : (theta n).Obj) :
    SimpIso ((realize (flags A q z)).obj t) ((realize (A (q (z 0) (z 1)))).obj t) where
  to := (send (oneLink A q z)).val t
  inv := (send (diagonal A q z)).val t
  left := by
    intro m x
    have w := Realization.send_comp (oneLink A q z) (diagonal A q z)
    rw [one_diag,Realization.send_unit] at w
    exact congrArg (fun g => (Transform.val g t).app (m := m) x) w.symm
  right := by
    intro m x
    have w := Realization.send_comp (diagonal A q z) (oneLink A q z)
    rw [diag_one,Realization.send_unit] at w
    exact congrArg (fun g => (Transform.val g t).app (m := m) x) w.symm

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
