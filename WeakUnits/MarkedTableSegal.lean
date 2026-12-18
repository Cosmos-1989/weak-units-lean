module
public import WeakUnits.RealizedTable

@[expose] public section

/-! # Realized interval contraction and the rectangular Segal map -/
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

namespace MarkedTable
variable {A q} (D : MarkedTable A q)

variable {t : (theta n).Obj}

def byLink (z : Names I a) (t : (theta n).Obj) :
    SimpIso (D.table.Cuts z t) ((fullProd (fun j => realize (A (entry q z j)))).obj t) where
  to := Pasting.Families.map (fun j : Fin a => (linkIso A q (sub z (unitStep j)) t).to)
  inv := Pasting.Families.map (fun j : Fin a => (linkIso A q (sub z (unitStep j)) t).inv)
  left x := funext fun j => (linkIso A q (sub z (unitStep j)) t).left (x j)
  right x := funext fun j => (linkIso A q (sub z (unitStep j)) t).right (x j)

theorem match_spine (z : Names I (a+1)) (t : (theta n).Obj) :
    (D.table.spine z t).thenMap (D.byLink z t).to = (matched A q z).val t := by
  apply Map.ext
  intro m x
  apply funext
  intro j
  have e := (Realization.send_comp (D.cut (unitStep j) z) (oneLink A q (sub z (unitStep j)))).symm
  exact congrArg (fun g => (Transform.val g t).app (m := m) x)
    (e.trans (congrArg send (D.single z j)))

theorem each_spine (h : ProductCompatible A) : D.table.SegalAt := by
  intro a z t
  cases a with
  | zero =>
    exact HEquiv.of_iso ⟨D.table.spine z t,⟨fun _ => (),fun _ _ => rfl⟩,
      fun _ => rfl,fun _ => funext fun i => Fin.elim0 i⟩
  | succ a =>
    refine HEquiv.cancel_right (HEquiv.of_iso (D.byLink z t)) ?_
    rw [D.match_spine]
    exact matched_equiv A q h z t

theorem segal (h : ProductCompatible A) : Segal D.table.rows :=
  D.table.segal D.constant D.complete.regular (D.each_spine h)

abbrev objects := D.table.objects D.constant

def singleBand (z : Names I 1) (t : (theta n).Obj) :
    SimpIso ((realize (A (q (z 0) (z 1)))).obj t)
      (Rows.band D.objects t (z 0) (z 1)).toSimp :=
  (linkIso A q z t).symm.seq (D.table.bandAt D.constant z t)

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
