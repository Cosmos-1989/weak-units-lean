module
public import WeakUnits.FiniteTowerRecursion

@[expose] public section

/-! # Unit markings on a tower are uniquely determined by their outer test and their restrictions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
open Labels (FamilyOf ClassOf atoms down Correct)
open Disks (globes)
namespace Tower

open Labels.Arrays (UnitMarking Admits)

theorem family_ext {N : System S (site n)} {F G : FamilyOf N}
    (e : ∀ a i t, (F a).has i t ↔ (G a).has i t) : F = G := by
  funext a
  exact congrArg Marking.mk (funext fun i => funext fun t => propext (e a i t))

theorem zero_marks (A : Layer S) (F : FamilyOf (n := 0) (last A).system) :
    (last A).marks = F :=
  family_ext fun _ i => Fin.elim0 i

variable {U : Tower w A.next n} {F : FamilyOf (n := n+1) (extend h U.system)}

theorem determine (r : U.marks = down F) (t : UnitMarking F) :
    (step h A U).marks = F := by
  change lift h U.marks = F
  rw [r]
  apply family_ext
  intro a i
  induction i using Fin.cases with
  | zero => exact fun v => (t a v).symm
  | succ k =>
    intro v
    obtain ⟨x,y,w,rfl⟩ := String.as_bead (N := U.system) (x := (globes n).upper k) v
    exact Iff.rfl

theorem admits_iff (e : (step h A U).marks = F) :
    (step h A U).Recursive ↔ U.Recursive ∧ Admits F := by
  change U.Recursive ∧ Admits (N := U.system) (h := h) (step h A U).marks ↔ _
  rw [e]

theorem transfer_correct (r : (step h A U).Recursive) (e : (step h A U).marks = F) :
    Correct F := e ▸ r.correct

end Tower
end Native
end
end WeakUnits.Cells
