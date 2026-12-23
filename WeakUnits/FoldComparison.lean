module
public import WeakUnits.FoldInner

@[expose] public section

/-! # Iterated change of indexing category for complete Segal objects -/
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

abbrev extension (U : Pre (product n)) := (rho n).rightObj U
abbrev evaluation (U : Pre (product n)) : Transform (multi (extension U)) U := (rho n).eval U

def represented_zero (U : Pre (product 0)) :
    (rho 0).Represents (X := U) (Transform.id U) where
  lift f := f
  eval _ := rfl
  one e := e

theorem comparison (h : Fold n U) : Comparison U := by
  induction n with
  | zero =>
    have k := base_complete ((rho 0).right_fibrant h.injective)
    exact ⟨k,(represented_zero U).equivalent (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)⟩
  | succ n ih => exact step (@ih) h

theorem Fold.extend (h : Fold n U) : CompleteSegal (extension U) :=
  (comparison h).complete

theorem Fold.counit (h : Fold n U) (t) : HEquiv ((evaluation U).val t) :=
  (comparison h).evaluation t

abbrev unit (X : Pre (theta n)) : Transform X (extension (model X)) :=
  Index.fullLift (F := rho n) (replace (multi X))

theorem unit_evaluation (X : Pre (theta n)) :
    ((unit X).pull (rho n).toFun).thenMap (evaluation (model X)) = replace (multi X) :=
  Index.full_lift (F := rho n) _

theorem unit_equiv (k : CompleteSegal X) : ∀ t, HEquiv ((unit X).val t) := by
  have h := model_fold k
  apply (detect k.fibrant h.extend.fibrant (unit X)).mp
  intro t
  apply HEquiv.cancel_right (h.counit t)
  exact (congrArg (fun f => HEquiv (Transform.val f t)) (unit_evaluation X)).mpr
    (replace_equiv _ _)

/-- Both comparisons are pointwise homotopy equivalences at every dimension. -/
theorem comparison_theorem (n : Nat) :
    (∀ X : Pre (theta n), CompleteSegal X → Fold n (model X) ∧
      ∀ t, HEquiv ((unit X).val t)) ∧
    (∀ U : Pre (product n), Fold n U → CompleteSegal (extension U) ∧
      ∀ t, HEquiv ((evaluation U).val t)) :=
  ⟨fun _ k => ⟨model_fold k,unit_equiv k⟩,fun _ h => ⟨h.extend,h.counit⟩⟩

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
