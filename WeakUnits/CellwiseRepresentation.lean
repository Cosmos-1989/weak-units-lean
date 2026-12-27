module
public import WeakUnits.CellwiseSection
public import WeakUnits.ComparisonFamilies

@[expose] public section

/-! # The representative of Theorem 1.1 is the object of the inverse functor of Theorem 1.2 -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
open Rewriting.Construction.Tower.Replacement
open Theta Theta.Indexed
noncomputable section

open Rewriting.Construction.Representative (W₄)
open Theta.Positive (Related HomotopyChange)

abbrev selectedRealization := choose.follow realize

/-- The representative constructed by the relative section, evaluated
at each complete Θ₄-space. Each of the two composites is homotopic
to the identity through transformations of presheaves. -/
theorem theorem_1_1 :
    ∃ (p : HomotopyChange (P := W₄) selectedRealization.toFun (RelFun.identity models).toFun)
      (q : HomotopyChange (P := W₄) (RelFun.identity models).toFun selectedRealization.toFun),
      (∀ X, Related ((p.val X).thenMap (q.val X)) (Transform.id _)) ∧
      (∀ X, Related ((q.val X).thenMap (p.val X)) (Transform.id _)) :=
  HomotopyChange.both (P := W₄)
    (u := RelFun.identity models) (v := selectedRealization)
    (fun _ h => h.1.fibrant.injective) theta_diagrams.2

/-- Unpacked form at a prescribed space. The strict object is in the
cellwise source and its underlying globular structure has recursive
weak units. The labels on both maps are in the original Θ₄ model. -/
theorem represent (X : Pre (Theta.theta 4)) (h : W₄ X) :
    ∃ A : source.Obj, Native.FourNerve.Recursive A.val ∧
      ∃ (p : Transform (Native.FourNerve.real A.val) X)
        (q : Transform X (Native.FourNerve.real A.val)),
        Positive.Realization.Pointwise p ∧ Positive.Realization.Pointwise q ∧
        Related (p.thenMap q) (Transform.id _) ∧ Related (q.thenMap p) (Transform.id _) := by
  let x : models.Obj := ⟨X,h⟩
  obtain ⟨p,q,e,k⟩ := theorem_1_1
  exact ⟨choose.obj x,(choose.obj x).property.recursive,p.val x,q.val x,
    p.equiv x,q.equiv x,e x,k x⟩

end
end WeakUnits.Cells.Algebraic
