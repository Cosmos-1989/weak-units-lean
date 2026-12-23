module
public import WeakUnits.FoldedSegal
public import WeakUnits.RightRepresentation

@[expose] public section

/-! # The inner comparison yields a complete rectangular layer -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Prolong.Full.InnerIndex (fetch rowIso rise_spines reflect_globular)
abbrev higher (n : Nat) := Prolong.Full.InnerIndex.along (rho n)

structure Comparison (U : Pre (product n)) : Prop where
  complete : CompleteSegal ((rho n).rightObj U)
  evaluation : ∀ t, HEquiv (((rho n).eval U).val t)

variable {U : Pre (product (n+1))}
variable (ih : ∀ {Z : Pre (product n)}, Fold n Z → Comparison Z) (h : Fold (n+1) U)
include ih h

theorem inner_evaluation (t) : HEquiv (((higher n).eval U).val t) := by
  rcases t with ⟨i,t⟩
  exact (HEquiv.of_iso (rowIso (rho n) U i ((rho n).obj t))).comp
    ((ih (h.row i)).evaluation t)

theorem inner_rows (i) : CompleteSegal (lane (rise (rho n) U) i) :=
  Row.complete_reflect
    (row_injective (Prolong.Full.InnerIndex.rise_fibrant (rho n) h.injective) i)
    (ih (h.row i)).complete (fetch (rho n) U i) (fun t => HEquiv.of_iso (rowIso (rho n) U i t))

theorem inner_layer : Layer (rise (rho n) U) := by
  have w := inner_evaluation ih h
  exact ⟨⟨(higher n).right_fibrant h.injective,
    reflect_globular ((higher n).eval U) w (inner_rows ih h 0) h.1.zero,
    rise_spines (rho n) h.injective h.1.spines⟩,
    (Prolong.Full.InnerIndex.axis_iff (rho n) ((higher n).eval U) w (rho_terminal n)).mpr h.2.1,
    inner_rows ih h⟩

theorem step : Comparison U := by
  have g := inner_layer ih h
  let i := Prolong.index (theta n)
  let j := higher n
  let e := (i.represented (j.rightObj U)).compose (j.represented U)
  have r : CompleteSegal (n := n+1) ((rho (n+1)).rightObj U) :=
    Row.complete_transfer g.complete ((rho (n+1)).right_fibrant h.injective)
      (Index.fullLift (F := j.seq i) (((i.eval (j.rightObj U)).pull j.toFun).thenMap
        (j.eval U))) (fun t => HEquiv.of_iso (e.iso t))
  exact ⟨r,e.equivalent (fun t => (g.toRegular.counit (j.obj t)).comp (inner_evaluation ih h t))⟩

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
