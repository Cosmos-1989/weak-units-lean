module
public import WeakUnits.TableSpine

@[expose] public section

/-! # Completeness of the row sum and mapping objects of a table -/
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

namespace Table
variable (T : Table I C)

variable (p : T.Constant)

open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rows (actual toHom toHom_natural toHom_equiv)
open Unital.Extension.Pin (DK)
open Assembly.Sums (complete_sum retract)

def forward (a : Nat) : Transform (rowAt T.rows a) (T.total a) where
  val _ := Pasting.identity _
  natural f x := T.act_inner f x.1 x.2

def back (a : Nat) : Transform (T.total a) (rowAt T.rows a) where
  val _ := Pasting.identity _
  natural f x := (T.act_inner f x.1 x.2).symm

def Complete (U : Table I (theta n)) := ∀ a z, CompleteSegal (U.val a z)

variable {U : Table I (theta n)}
theorem row_complete (h : U.Complete) (a : Nat) : CompleteSegal (rowAt U.rows a) :=
  retract (U.forward a) (U.back a) (fun _ _ _ => rfl) (complete_sum (h a))

theorem Complete.kan (h : U.Complete) : KanRows U.rows :=
  fun x => object_kan (row_complete h x.1).fibrant.injective x.2

theorem Complete.regular (h : U.Complete) : Regular U :=
  fun a z => object_kan (h a z).fibrant.injective

variable {X : Pre (wreath C)}
  (f : Mor (rectified T.rows) (restrict (Unital.outer C) X))
  (z : Names I 1) {x y : (ob X).obj 0} (l : x = actual (T.objects p) f (z 0))
  (r : y = actual (T.objects p) f (z 1))

def mapping : Transform (T.val 1 z) (hom X x y) where
  val t := (T.bandAt p z t).to.thenMap (toHom _ f l r t)
  natural g w := toHom_natural (T.objects p) f l r g (T.act_inner g z w).symm

theorem mapping_equiv (k : DK f) (t : C.Obj) : HEquiv ((T.mapping p f z l r).val t) :=
  (HEquiv.of_iso (T.bandAt p z t)).comp (toHom_equiv _ f l r k t)

theorem mapping_value (w : (T.Piece t z).obj n) :
    (((T.mapping p f z l r).val t).app w).val =
      (f.val (susp t)).app (((Rows.arrowMap (T.objects p)).val t).app ⟨z,w⟩) :=
  Rows.toHom_value _ f l r t ((T.bandAt p z t).to.app w)

end Table

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
