module
public import WeakUnits.TableUnitLaws

@[expose] public section

/-! # A completed realization with prescribed vertices and arrow labels -/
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

abbrev diskMarks := marks (Rows.pushUnit D.objects (D.unitBand e))
abbrev target := completed (D.diskMarks e)

structure Output where
  f : Mor (rectified D.table.rows) (restrict (Unital.outer (theta n)) (D.target e))
  realized : Realizes (D.diskMarks e) f
  label : Mor M (restrict (site (n+1)) (D.target e))
  objects : label.val (pt (theta n)) =
    (o.thenMap (Rows.root D.objects).inv).thenMap (f.val (pt (theta n)))
  arrows : ∀ t, label.val (susp t) =
    ((a.val (1,t)).thenMap ((Rows.arrowMap D.objects).val t)).thenMap (f.val (susp t))

def output (w : ∀ x, D.Weak h x (e x)) (l : Aligned D.objects a o) :
    D.Output e a o := by
  let k := D.complete.kan
  let s := D.segal h
  let u := D.laws h e w
  let b := Table.row_complete D.complete 1
  have z := Rows.unitalization D.objects k s (D.unitBand e) u b
  let f := z.choose
  have g := Rows.extend_labels D.objects k s (D.unitBand e) u b a o l
    z.choose_spec.complete.fibrant.injective f
  exact ⟨f,z.choose_spec,g.choose,g.choose_spec.1,g.choose_spec.2⟩

namespace Output
variable {D e a o} (G : D.Output e a o)

def obj (x : I) : (ob (C := theta n) (D.target e)).obj 0 := actual D.objects G.f x

theorem dense : Outer.DK.Dense (C := theta n) (X := D.target e) G.obj :=
  Rows.onto D.objects G.f G.realized.fixed

theorem vertex (t : (M.obj (pt (theta n))).obj 0) :
    (G.label.val (pt (theta n))).app t = G.obj (o.app t) := by
  rw [G.objects]
  rfl

theorem arrow_value (t : (theta n).Obj) (v : (M.obj (susp t)).obj m) :
    (G.label.val (susp t)).app v =
      (G.f.val (susp t)).app (((Rows.arrowMap D.objects).val t).app ((a.val (1,t)).app v)) := by
  rw [G.arrows]
  rfl

end Output

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
