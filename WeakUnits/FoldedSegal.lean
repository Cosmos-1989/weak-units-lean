module
public import WeakUnits.InnerGlobularity
public import WeakUnits.RowFactorization

@[expose] public section

/-! # Complete n-fold Segal spaces on the full product of simplex categories -/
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

/-- Injective model. The zero row is homotopically constant, the outer
Segal and completeness conditions hold, and all rows are themselves
complete in the remaining directions. -/
def Fold : (n : Nat) → Pre (product n) → Prop
  | 0, U => InjectiveFibrant U
  | n+1, U => Regular U ∧ AxisComplete U ∧ ∀ i, Fold n (lane (C := product n) U i)

theorem Fold.injective (h : Fold n U) : InjectiveFibrant U := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1.injective

theorem Fold.row {U : Pre (product (n+1))} (h : Fold (n+1) U) (i : Nat) :
    Fold n (lane (C := product n) U i) := h.2.2 i

theorem base_complete {X : Pre (theta 0)} (k : InjectiveFibrant X) : CompleteSegal X := by
  refine ⟨⟨k,fun t => (exact_mapping _).mp ?_⟩,trivial⟩
  have e : (Support.thetaSystem 0).core t = full _ := Part.ext fun _ => iff_of_true trivial trivial
  rw [e]
  exact Exact.refl _ _

theorem fold_of_layer {B : Pre (delta (theta n))} {U : Pre (product (n+1))}
    (ih : ∀ {X : Pre (theta n)} {Z : Pre (product n)}, CompleteSegal X →
      InjectiveFibrant Z → ∀ p : Transform (multi X) Z, (∀ t, HEquiv (p.val t)) → Fold n Z)
    (h : Layer B) (k : InjectiveFibrant U) (p : Transform (descend (rho n) B) U)
    (w : ∀ x, HEquiv (p.val x)) : Fold (n+1) U := by
  have r : Regular U := ⟨k,Prolong.Full.InnerIndex.globular (rho n) p w h.zero,
    Prolong.Full.InnerIndex.segal (rho n) p w h.injective k h.spines⟩
  exact ⟨r,(Prolong.Full.InnerIndex.axis_iff (rho n) p w (rho_terminal n)).mp h.axis,
    fun i => ih (h.each i) (row_injective r.fibrant i) (laneMap p i) (fun _ => w _)⟩

theorem forward (h : CompleteSegal X) (k : InjectiveFibrant U)
    (p : Transform (multi X) U) (w : ∀ t, HEquiv (p.val t)) : Fold n U := by
  induction n with
  | zero => exact k
  | succ n ih =>
    obtain ⟨q,_,e⟩ := Row.extend_across (X := sample (C := theta n) X)
      (Prolong.Full.InnerIndex.along (rho n)).toFun k p w
    exact fold_of_layer (n := n) (@ih) (Prolong.Full.layer h) k q e

abbrev model (X : Pre (theta n)) := fibrantModel (multi X)

theorem model_fold (h : CompleteSegal X) : Fold n (model X) :=
  forward h (replace_fibrant (X := multi X) (fun _ => object_kan h.fibrant.injective _))
    (replace _) (replace_equiv _)

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
