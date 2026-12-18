module
public import WeakUnits.RealizedWeakUnits
public import WeakUnits.TransferTranslation

@[expose] public section

/-! # From equivalences of realized translations to the rectangular unit laws -/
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

open Pasting.Translation (Test hold hold_apply hold_path)
open Pasting.Coordinates (joint)
open Rows (band)
variable {x y z : I} {r t : (theta n).Obj}

open Pasting.Translation (evaluate multiply test_iff flip)
variable (h : ProductCompatible A)

variable (e : ∀ x, UnitAt A q x)

theorem translateL (w : D.Weak h x (e x)) (t : (theta n).Obj) (y : I) :
    Rows.ActionL D.objects (D.unitBand e) x t y :=
  Pasting.Translation.transfer_test
    ((test_iff (D.binary h x x y t) ((D.out x x y).val t) (liftUnit t (e x))).mpr (w.left y t))
    (D.tag x x y t) (D.pin x x t) (D.slot x y t) (band D.objects t x y).incl _
    (D.move x x t (e x)) _ _ _ (D.first x x y t) (D.second x x y t) (D.composite x x y t)

theorem translateR (w : D.Weak h x (e x)) (t : (theta n).Obj) (y : I) :
    Rows.ActionR D.objects (D.unitBand e) x t y := by
  obtain ⟨K,s,r,l,b,k,u,v,g⟩ := Pasting.Translation.transfer_test
    ((test_iff (flip (D.binary h y x x t)) ((D.out y x x).val t) (liftUnit t (e x))).mpr
      (w.right y t)) (D.tag y x x t) (D.pin x x t) (D.slot y x t) (band D.objects t y x).incl _
    (D.move x x t (e x)) _ _ _ (D.second y x x t) (D.first y x x t) (D.composite y x x t)
  exact ⟨K,s,r,l,b,k,v,u,g⟩

theorem laws (w : ∀ x, D.Weak h x (e x)) : Rows.UnitLaws D.objects (D.unitBand e) :=
  ⟨fun x => D.idempotent h e (w x),fun x => D.translateL h e (w x),
    fun x => D.translateR h e (w x)⟩

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
