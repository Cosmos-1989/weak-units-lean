module
public import WeakUnits.RowStrings

@[expose] public section

/-! # Evaluation of the counit on vertices and columns of a rectangle -/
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

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

open Unital.Extension (node face)
open Unital.Extension.Pin (strings)

theorem corner_square (i : Fin (a+1)) (z : ((extended R).obj (block a t)).obj n) :
    (overObject O t).to.app ((node (extended R) (block a t) i).app z) =
      (vread R t i).app (((ε R).val (a,t)).app z) := by
  let q : (delta C).hom (0,t) (0,C.pt) := (Arrow.ident 0,C.last t)
  let r : (delta C).hom (0,t) (a,t) := (Arrow.pick i,C.unit t)
  have h : (lattice C).has q := ⟨Increasing.ident _,trivial⟩
  have k : (lattice C).has r := ⟨Increasing.of_hits fun i => Fin.elim0 i,trivial⟩
  let p := Unital.Extension.atPoint (block a t) i
  have e : mul ((index C).map q) p = (index C).map r :=
    point (s := t) (S := block a t) rfl
  let y := (node (extended R) (block a t) i).app z
  have w := (on_zero O _ (Increasing.ident 0) (C.last t) (((ε R).val (0,C.pt)).app y)).symm
  refine w.trans (((ε R).natural q h y).symm.trans ?_)
  have u := Unital.Extension.by_comp (P := extended R) (f := (index C).map q)
    (h := h.1) (l := fromPoint p) (w := k.1) e z
  exact (congrArg ((ε R).val (0,t)).app u).trans ((ε R).natural r k z)

theorem column_square (j : Fin a) :
    column (block a t) j = uniform (unitStep j).val (C.unit t) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro i u w _
  obtain rfl := edge_unique _ w
  rfl

theorem evaluate_column (j : Fin a) (z : ((extended R).obj (block a t)).obj n) :
    (overArrow O t).to.app ((Boundary.atColumn (extended R) (block a t) j).app z) =
      (eread R t j).app (((ε R).val (a,t)).app z) := by
  let u : (delta C).hom (1,t) (a,t) := ((unitStep j).val,C.unit t)
  have h : (lattice C).has u := ⟨(unitStep j).property,trivial⟩
  refine Eq.trans ?_ ((ε R).natural u h z)
  exact congrArg ((ε R).val (1,t)).app (Probes.action_eq (extended R)
    (Boundary.column_mem _ _ _) ((index C).keep h) (column_square j) z)

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
