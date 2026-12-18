module
public import WeakUnits.TableOutput

@[expose] public section

/-! # The recursive mapping equivalence agrees exactly with given arrow labels -/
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

open Rows (Aligned ArrowData actual)
open Unital.Extension.Pin (completed Realizes)
open Unital.Extension.Pin.Units (marks)
open Outer (ob CompleteSegal)
variable {M : Space (site n).step} (a : ArrowData M D.table.rows)
  (o : Map (M.obj (pt (theta n))) (discrete I))

namespace Output
variable {D e a o} (G : D.Output e a o)
  {u v : (ob (C := theta n) (D.target e)).obj 0}
  (l : u = G.obj x) (r : v = G.obj y)

def mapping (l : u = G.obj x) (r : v = G.obj y) :
    Transform (H A q x y) (Outer.Action.hom (C := theta n) (D.target e) u v) :=
  (send (diagonal A q (Table.two x y))).thenMap
    (D.table.mapping D.constant G.f (Table.two x y) l r)

theorem equivalence : Pointwise (G.mapping l r) :=
  fun t => (HEquiv.of_iso (linkIso A q (Table.two x y) t).symm).comp
    (D.table.mapping_equiv D.constant G.f (Table.two x y) l r G.realized.fixed t)

def project (x y : I) (t : (theta n).Obj) :=
  (D.pin x y t).thenMap ((Rows.arrowMap D.objects).val t)

theorem computes (t : (theta n).Obj) (b : ((H A q x y).obj t).obj m) :
    (((G.mapping l r).val t).app b).val = (G.f.val (susp t)).app ((project (D := D) x y t).app b) :=
  D.table.mapping_value D.constant G.f (Table.two x y) l r
    (t := t) (((send (diagonal A q (Table.two x y))).val t).app b)

theorem tracks (t : (theta n).Obj) (v : (M.obj (susp t)).obj m)
    (b : ((H A q x y).obj t).obj m) (d : (a.val (1,t)).app v = (D.pin x y t).app b) :
    (((G.mapping l r).val t).app b).val = (G.label.val (susp t)).app v :=
  (G.computes l r t b).trans ((congrArg (fun c =>
    (G.f.val (susp t)).app (((Rows.arrowMap D.objects).val t).app c)) d.symm).trans
      (G.arrow_value t v).symm)

end Output

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
