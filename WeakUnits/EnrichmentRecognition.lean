module
public import WeakUnits.EnrichmentTranslations

@[expose] public section

/-! # Reconstruction detects and reflects weak units without making a choice of units -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
open Disks (globes)
open Labels.Arrays (Closed table)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test)
open Tower.Tensor.Coherent (duplicate combine)
open Pasting.Translation (test_iff)
open Labels.Arrays (liftEntry WeakAt)
theorem weak_iff (p : Vertex (H x x)) : Weak D p ↔ Outer D (read D p) := by
  have id := classes D (times D p p) p
  rw [read_product] at id
  exact ⟨fun q => ⟨id.mp q.idem,fun y t => (left_iff D p y t).mp (q.left y t),
    fun y t => (right_iff D p y t).mp (q.right y t)⟩,
    fun q => ⟨id.mpr q.idem,fun y t => (left_iff D p y t).mpr (q.left y t),
      fun y t => (right_iff D p y t).mpr (q.right y t)⟩⟩

theorem outer_iff (p : Edge D x x (theta n).pt) : Outer D p ↔ Weak D (value D p) := by
  rw [weak_iff,read_value]

theorem recursive_iff : (tower D).Recursive ↔ Unital D := by
  constructor
  · intro r x
    obtain ⟨p,h⟩ := r.2.units PUnit.unit x
    exact ⟨value D (x := x) (y := x) p,(outer_iff D (x := x) p).mp h⟩
  intro u
  refine ⟨admissible D,closed D,?_⟩
  intro a x
  cases a
  obtain ⟨p,h⟩ := u x
  exact ⟨read D p,(weak_iff D p).mp h⟩

def model (u : Unital D) : Model (n+1) := ⟨tower D,(recursive_iff D).mpr u⟩

end
end WeakUnits.Cells.Native.Enrichment
