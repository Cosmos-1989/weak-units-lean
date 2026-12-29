module
public import WeakUnits.ChosenMappingTest
public import WeakUnits.RecursiveRealizationTheorem
public import WeakUnits.GlobularRepresentation

@[expose] public section

/-! # The selected strict representative also realizes recursively, uniquely over its comparison -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

open Realization (Pointwise)
open Outer (CompleteSegal)
open Rect.Multi (Top)
variable {X : Pre (theta 4)}

theorem comparison_to {A : Model 4} (P : Display A) (k : CompleteSegal X)
    (j : Transform (A.val.real .unit) X) (w : Pointwise j) :
    ∃ p : Transform P.obj X, Pointwise p ∧ Related (P.compare.thenMap p) j ∧
      (∀ p' : Transform P.obj X, Related (P.compare.thenMap p') j → Related p' p) ∧
      ∃ q : Transform X P.obj, Related (p.thenMap q) (Transform.id _) ∧
        Related (q.thenMap p) (Transform.id _) := by
  obtain ⟨p,e,t,u⟩ := P.along k j w
  exact ⟨p,e,t,fun p' h => (u p' h).symm,e.local.inverse P.complete k⟩

theorem theorem_1_1 (k : CompleteSegal X) (t : Top X) :
    let A := Globular.selected k t
    let P := recursive A
    ∃ j : Transform (A.val.real .unit) X, Pointwise j ∧
    ∃ p : Transform P.obj X, Pointwise p ∧ Related (P.compare.thenMap p) j ∧
      (∀ p' : Transform P.obj X, Related (P.compare.thenMap p') j → Related p' p) ∧
      ∃ q : Transform X P.obj, Related (p.thenMap q) (Transform.id _) ∧
        Related (q.thenMap p) (Transform.id _) := by
  obtain ⟨j,w⟩ := selected_comparison k t
  exact ⟨j,w,comparison_to _ k j w⟩

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
