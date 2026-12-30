module
public import WeakUnits.PathSpanResolutions
public import WeakUnits.DirectComparison
public import WeakUnits.GridGenerators

@[expose] public section

/-! # Uniform resolutions on all complete truncated n-fold presheaves -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Ordinary (Relative RelFun Change Zigzag)
open Multi
noncomputable section
universe i j
variable {n : Nat}
def gridTheory (n : Nat) :
    Theory (C := product n) (fun X => Iterated n X ∧ TopDiscrete n X) := by
  apply (Presentation.top n).change
  intro U
  rw [truncated_iff,iterated_iff]
  exact ⟨fun ⟨h,t⟩ => ⟨h,(topDiscrete_iff h).mpr t⟩,
    fun ⟨h,t⟩ => ⟨h,(topDiscrete_iff h).mp t⟩⟩

def Resolves {I : Relative.{i,j}} (A B : RelFun I (models n)) :=
  ∃ (H : RelFun I (models n)) (p : Change H A) (q : Change H B),
    (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
      ∀ X t, Pasting.TrivialFibration ((q.val X).val t)

theorem grid_spans {I : Relative.{i,j}} (A B : RelFun I (models n)) :
    Zigzag A B ↔ Resolves A B :=
  CommonSpan.zigzag_trivial (gridTheory n) (A := A) (B := B)

end
end WeakUnits.Theta.Positive.Rect.Direct
