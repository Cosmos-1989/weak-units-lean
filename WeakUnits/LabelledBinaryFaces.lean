module
public import WeakUnits.FixedUnitLabels
public import WeakUnits.LabelledComposition

@[expose] public section

/-! # Both simultaneous faces of a labelled binary string -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {N : System A.next (site n)} {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {x y z : A.X a}
open Labels.Joint (individual edge)

open Twin (panel bothCols)
open Family.Mark (positive_leg)
variable {R Q : (theta n).Obj}
    (s : (N.atShape R).X (bd x y)) (t : (N.atShape R).X (bd y z))

theorem binary_pull (h : d < w) (g : (theta n).hom Q R) (k : (site n).has g) :
    (String.bin (N := N) s t).along h (bothCols g) ⟨Increasing.ident _,fun _ _ _ => k⟩ =
      String.bin (N := N) ((N.pull g k).val _ s) ((N.pull g k).val _ t) := by
  refine String.ext (fun _ _ => rfl) ?_
  intro j
  change Fin 2 at j
  have l : j = 0 ∨ j = 1 := by omega
  rcases l with rfl|rfl
  · refine heq_of_eq (((String.bin (N := N) s t).singleton h (l := 0) (by change _ ≤ 2; decide)
      (String.picked (bothCols g) ⟨Increasing.ident _,fun _ _ _ => k⟩ (0 : Fin 2))).trans ?_); rfl
  refine heq_of_eq (((String.bin (N := N) s t).singleton h (l := 1) (by change _ ≤ 2; decide)
    (String.picked (bothCols g) ⟨Increasing.ident _,fun _ _ _ => k⟩ (1 : Fin 2))).trans ?_); rfl

def binary : ((T a).obj (panel R)).obj 0 :=
  ((p a).val (panel R)).app (String.bin (N := N) s t)

theorem binary_faces (g : (theta n).hom Q R) (k : (site n).has g) :
    ((T a).act (bothCols g)).app (binary p s t) =
      binary p ((N.pull g k).val _ s) ((N.pull g k).val _ t) :=
  ((p a).natural (n := 0) (bothCols g) ⟨Increasing.ident _,fun _ _ _ => k⟩
    (String.bin (N := N) s t)).symm.trans
      (congrArg (((p a).val _).app (m := 0)) (binary_pull s t h g k))

theorem binary_leg (j : Side) :
    ((T a).act (leg R j)).app (binary p s t) =
      ((p a).val (susp R)).app (m := 0)
        ((String.bin (N := N) s t).along h (leg R j) (positive_leg (site n) _ _)) :=
  ((p a).natural (n := 0) (leg R j) (positive_leg (site n) _ _) (String.bin (N := N) s t)).symm

end
end WeakUnits.Cells.Native.Recognition
