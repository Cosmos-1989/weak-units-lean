module
public import WeakUnits.AxisMorphisms
public import WeakUnits.InnerSegalCompletion

@[expose] public section

/-! # Recovering a theta diagram before outer completion -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex KanObject HEquiv SimpIso)
variable {C : Cat} {X Y Z : Pre C} {n m k : Nat}
namespace Positive
open Strings Collapse.Wreath

namespace Rect
noncomputable section
namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
open Outer (CompleteSegal)
variable {U V W : Pre (product n)} {R S T : Pre (product (n+1))}

/-- The outer Segal direction need not be complete. -/
structure InnerClosed (R : Pre (product (n+1))) extends Regular R where
  each : ∀ i, Fold n (lane (C := product n) R i)

theorem Fold.inner (h : Fold (n+1) R) : InnerClosed R := ⟨h.1,h.row⟩

namespace OuterStep
open Prolong.Full.InnerIndex (fetch rowIso rise_spines reflect_globular)

abbrev raw (R : Pre (product (n+1))) : Pre (theta (n+1)) := recover (rise (rho n) R)

abbrev comparison (R : Pre (product (n+1))) : Transform (multi (raw R)) R :=
  (((Prolong.index (theta n)).eval (rise (rho n) R)).pull (higher n).toFun).thenMap
    ((higher n).eval R)

abbrev along (p : Transform R S) : Transform (raw R) (raw S) :=
  (Prolong.index (theta n)).rightMap ((higher n).rightMap p)

theorem along_id (R : Pre (product (n+1))) :
    along (Transform.id R) = Transform.id (raw R) := by
  have e : (higher n).rightMap (Transform.id R) = Transform.id (rise (rho n) R) :=
    Index.full_unique ((higher n).eval_natural _)
  unfold along
  rw [e]
  exact Index.full_unique ((Prolong.index (theta n)).eval_natural _)

theorem along_comp (p : Transform R S) (q : Transform S T) :
    along (p.thenMap q) = (along p).thenMap (along q) := by
  unfold along
  erw [(higher n).right_comp p q,(Prolong.index (theta n)).right_comp]
  rfl

theorem square (p : Transform R S) :
    (comparison R).thenMap p = ((along p).pull (rho (n+1)).toFun).thenMap (comparison S) := by
  let i := Prolong.index (theta n)
  let j := higher n
  exact (congrArg (fun f => ((i.eval (j.rightObj R)).pull j.toFun).thenMap f)
    (j.eval_natural p).symm).trans
    (congrArg (fun f => (Transform.pull f j.toFun).thenMap (j.eval S))
      (i.eval_natural (j.rightMap p)).symm)

variable (h : InnerClosed R)
include h

theorem inner (t) : HEquiv (((higher n).eval R).val t) := by
  rcases t with ⟨i,t⟩
  exact (HEquiv.of_iso (rowIso (rho n) R i ((rho n).obj t))).comp ((h.each i).counit t)

theorem row (i) : CompleteSegal (lane (rise (rho n) R) i) :=
  Row.complete_reflect
    (row_injective (Prolong.Full.InnerIndex.rise_fibrant (rho n) h.injective) i)
    (h.each i).extend (fetch (rho n) R i) (fun t => HEquiv.of_iso (rowIso (rho n) R i t))

theorem regular : Regular (rise (rho n) R) :=
  ⟨(higher n).right_fibrant h.injective,
    reflect_globular ((higher n).eval R) (inner h) (row h 0) h.zero,
    rise_spines (rho n) h.injective h.spines⟩

theorem comparison_equiv (t) : HEquiv ((comparison R).val t) :=
  ((regular h).counit ((higher n).obj t)).comp (inner h t)

theorem fibrant : SegalFibrant (Support.thetaSystem (n+1)) (raw R) :=
  (regular h).segal_fibrant (row h 1)

theorem inner_complete : Unital.Change.InnerComplete (raw R) :=
  (regular h).inner_complete (row h 1)

theorem test : Outer.DK.Test (C := theta n) (Realization.Completion.unit (raw R)) :=
  Unital.Mosaic.Flow.Travel.unit_test (fibrant h) (inner_complete h)

end OuterStep
end Multi
end
end Rect
end Positive
end WeakUnits.Theta
