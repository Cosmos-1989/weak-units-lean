module
public import WeakUnits.ReadingFourDisks

@[expose] public section

/-! # Preservation on the marked nerve is exactly preservation of the four classes of units -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

variable {p : StrictMap U V}

theorem unital_of_marked (e : Labels.Preserves (onAll p) (D₀ U) (D₀ V)) :
    StrictMap.Unital p := by
  constructor
  · intro a x t r
    have h := e .unit (0 : Fin 4) (j₁ U t) ⟨a,x,t,r,rfl⟩
    change (marks V).has (0 : Fin 4)
      (((onNerve p).val ((globes 4).upper (0 : Fin 4))).app (m := 0) (j₁ U t)) at h
    rw [disk₁] at h
    exact read_unit (j := j₁ V) (recover₁ V) (fun _ => rfl) h
  · intro a x t r
    have h := e .unit (1 : Fin 4) (j₂ U t) ⟨a,x,t,r,rfl⟩
    change (marks V).has (1 : Fin 4)
      (((onNerve p).val ((globes 4).upper (1 : Fin 4))).app (m := 0) (j₂ U t)) at h
    rw [disk₂] at h
    exact read_unit (j := j₂ V) (recover₂ V) (fun _ => rfl) h
  · intro a x t r
    have h := e .unit (2 : Fin 4) (j₃ U t) ⟨a,x,t,r,rfl⟩
    change (marks V).has (2 : Fin 4)
      (((onNerve p).val ((globes 4).upper (2 : Fin 4))).app (m := 0) (j₃ U t)) at h
    rw [disk₃] at h
    exact read_unit (j := j₃ V) (recover₃ V) (fun _ => rfl) h
  · intro a x t r
    have h := e .unit (3 : Fin 4) (j₄ U t) ⟨a,x,t,r,rfl⟩
    change (marks V).has (3 : Fin 4)
      (((onNerve p).val ((globes 4).upper (3 : Fin 4))).app (m := 0) (j₄ U t)) at h
    rw [disk₄] at h
    exact read_unit (j := j₄ V) (recover₄ V) (fun _ => rfl) h

theorem marked_iff (r : Recursive U) (s : Recursive V) :
    (strict p).Marked ↔ StrictMap.Unital p := by
  change Labels.Preserves (onAll p) (tower U).marks (tower V).marks ↔ _
  rw [intrinsic₀ r.tower.tail,intrinsic₀ s.tower.tail]
  exact ⟨unital_of_marked,fun e => keeps₀ e⟩

theorem preserves_iff (r : Recursive U) (s : Recursive V) :
    (strict p).Preserves r.tower s.tower ↔ StrictMap.Unital p :=
  (Tower.Strict.preserves_iff _ _ _).trans (marked_iff r s)

end
end WeakUnits.Cells.Native.FourNerve
