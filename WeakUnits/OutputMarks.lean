module
public import WeakUnits.OutputMapping

@[expose] public section

/-! # Preservation of the components of the specified unit representatives -/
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

open Unital.Extension.Pin.Units (edge at_class)

theorem chosen (x : I) :
    (project (D := D) x x (theta n).pt).app (e x) =
      edge (Rows.pushUnit D.objects (D.unitBand e)) (Rows.named D.objects x) := by
  let b := Rows.named D.objects x
  have m : Rows.name D.objects b = x := Rows.name_named D.objects x
  let g (y : I) := ((Rows.arrowMap D.objects).val (theta n).pt).app ((D.unitBand e y).val)
  exact congrArg g m.symm

theorem marked (t : (M.obj (susp (theta n).pt)).obj 0) (w : UnitAt A q x)
    (c : ((H A q x x).obj (theta n).pt).cls w = ((H A q x x).obj (theta n).pt).cls (e x))
    (b : (a.val (1,(theta n).pt)).app t = (D.pin x x _).app w) :
    Boundary.Marked (D.target e) (0 : Fin (n+1)) ((G.label.val (susp (theta n).pt)).app t) := by
  let z := (project (D := D) x x (theta n).pt).app w
  have s : ((D.diskMarks e).sub ()).has z :=
    (at_class _ _).mpr ⟨Rows.named D.objects x,
      (congrArg (project (D := D) x x (theta n).pt).components c).trans
        (congrArg ((rectified D.table.rows).obj (susp (theta n).pt)).cls (chosen (D := D) (e := e) x))⟩
  have k : Boundary.Marked (D.target e) (0 : Fin (n+1)) ((G.f.val (susp (theta n).pt)).app z) := by
    have g := G.realized.labels () z s
    change (Outer.one (C := theta n) (D.target e)).saturation.has (m := 0) ((G.f.val (susp (theta n).pt)).app
      (((rectified D.table.rows).obj _).constant z 0)) at g
    erw [Simp.constant_zero _ z] at g
    exact g
  exact (congrArg (Boundary.Marked (D.target e) (0 : Fin (n+1)))
    ((congrArg (fun c => (G.f.val (susp (theta n).pt)).app
      (((Rows.arrowMap D.objects).val (theta n).pt).app c)) b.symm).trans
        (G.arrow_value _ t).symm)).mp k

end Output

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
