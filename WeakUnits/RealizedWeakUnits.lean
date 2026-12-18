module
public import WeakUnits.TableTriangles

@[expose] public section

/-! # Idempotence and the two translations in the recursively realized mapping objects -/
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

abbrev UnitAt (A : ∀ j, Marking (globes n) (P j)) (q : I → I → J) (x : I) :=
  ((H A q x x).obj (theta n).pt).obj 0

def liftUnit (t : (theta n).Obj) (u : UnitAt A q x) :=
  ((H A q x x).act ((theta n).last t)).app u

def product (x y z : I) (t : (theta n).Obj) :=
  multiply (D.binary h x y z t) ((D.out x y z).val t)

def left (u : UnitAt A q x) (y : I) (t : (theta n).Obj) :=
  (evaluate (D.binary h x x y t) (liftUnit t u)).thenMap ((D.out x x y).val t)

def right (u : UnitAt A q x) (y : I) (t : (theta n).Obj) :=
  (evaluate (flip (D.binary h y x x t)) (liftUnit t u)).thenMap ((D.out y x x).val t)

structure Weak (x : I) (u : UnitAt A q x) : Prop where
  idem : ((H A q x x).obj (theta n).pt).cls ((D.product h x x x (theta n).pt).app (u,u)) =
    ((H A q x x).obj (theta n).pt).cls u
  left : ∀ y t, HEquiv (D.left h u y t)
  right : ∀ y t, HEquiv (D.right h u y t)

variable (e : ∀ x, UnitAt A q x)
def unitBand : Rows.Candidate D.objects :=
  fun x => (D.slot x x (theta n).pt).to.app (e x)

theorem idempotent (w : D.Weak h x (e x)) :
    (Rows.triangle D.table.rows (theta n).pt).Forms
      (Rows.baseUnit D.objects (D.unitBand e) x)
      (Rows.baseUnit D.objects (D.unitBand e) x)
      (Rows.baseUnit D.objects (D.unitBand e) x) := by
  let r := (theta n).pt
  let k := D.binary h x x x r
  let z := k.choose.app (m := 0) (e x,e x)
  have l := (k.choose_spec.2.post (Pasting.Coordinates.base _ _)).vertices (e x,e x)
  have j := (k.choose_spec.2.post (Pasting.Coordinates.read _ _)).vertices (e x,e x)
  let g := D.tag x x x r
  let f := D.pin x x r
  have u {p : Map ((mid A q x x x).obj r) ((H A q x x).obj r)}
      {b : Map (D.table.rows.obj (2,r)) (D.table.rows.obj (1,r))}
      (a : g.thenMap b = p.thenMap f)
      (t : ((H A q x x).obj r).cls (p.app z) = ((H A q x x).obj r).cls (e x)) :
      Homotopic ((hold (discrete Unit) (g.app z)).thenMap b) (hold _ (f.app (e x))) := by
    have y := congrArg (fun p => Map.app p (m := 0) z) a
    exact (Homotopic.of_eq (hold_apply (X := discrete Unit) (g.app z) b)).trans (hold_path _ (by
      exact (congrArg (D.table.rows.obj (1,r)).cls y).trans (congrArg f.components t)))
  exact ⟨hold _ (g.app z),u (D.first x x x r) l,u (D.second x x x r) j,
    u (D.composite x x x r) w.idem⟩

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
