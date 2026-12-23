module
public import WeakUnits.FoldComparison

@[expose] public section

/-! # The natural comparison squares and detection of weak equivalences -/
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

abbrev fromAxis (f : Transform U Z) := (rho n).rightMap f
abbrev toAxis (f : Transform X Y) := fibrantMap (f.pull (rho n).toFun)

theorem fromAxis_id (U : Pre (product n)) :
    fromAxis (Transform.id U) = Transform.id (extension U) :=
  Index.full_unique ((rho n).eval_natural (Transform.id U))

theorem fromAxis_comp {T : Pre (product n)} (f : Transform U Z) (g : Transform Z T) :
    fromAxis (f.thenMap g) = (fromAxis f).thenMap (fromAxis g) :=
  (rho n).right_comp f g

theorem unit_natural (f : Transform X Y) :
    f.thenMap (unit Y) = (unit X).thenMap (fromAxis (toAxis f)) := by
  apply Index.full_unique
  have e := congrArg (fun p => (f.pull (rho n).toFun).thenMap p) (unit_evaluation Y)
  have v := congrArg (fun p => ((unit X).pull (rho n).toFun).thenMap p)
    ((rho n).eval_natural (toAxis f))
  have l := congrArg (fun p => p.thenMap (toAxis f)) (unit_evaluation X)
  exact e.trans ((Row.replace_natural _).symm.trans (l.symm.trans v.symm))

theorem model_iff (k : CompleteSegal X) (l : CompleteSegal Y) (f : Transform X Y) :
    (∀ t, HEquiv ((toAxis f).val t)) ↔ ∀ t, HEquiv (f.val t) :=
  (forall_congr' fun t => replace_iff (f.pull (rho n).toFun) t).trans
    (detect k.fibrant l.fibrant f)

theorem extension_iff (k : Fold n U) (l : Fold n Z) (f : Transform U Z) :
    (∀ t, HEquiv ((fromAxis f).val t)) ↔ ∀ t, HEquiv (f.val t) := by
  have e := (rho n).eval_natural f
  rw [← detect k.extend.fibrant l.extend.fibrant (fromAxis f)]
  apply forall_congr'
  intro t
  have v := congrArg (fun g => HEquiv (Transform.val g t)) e
  exact ⟨fun h => HEquiv.cancel_left (k.counit t) (v.mp (h.comp (l.counit t))),
    fun h => HEquiv.cancel_right (l.counit t) (v.mpr ((k.counit t).comp h))⟩

theorem evaluation_natural (f : Transform U Z) :
    (toAxis (fromAxis f)).thenMap (fibrantMap (evaluation Z)) =
      (fibrantMap (evaluation U)).thenMap (fibrantMap f) :=
  congrArg fibrantMap ((rho n).eval_natural f)

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
