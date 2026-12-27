module
public import WeakUnits.FixedUnitProducts

@[expose] public section

/-! # Fixed-face recognition supplies both marking and composition conditions -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {M : System S (site n)} {Y : B → Pre (theta n)}
    (q : ∀ a, Mor (M.space a) (restrict (site n) (Y a))) (F : FamilyOf M)

def Detects :=
  ∀ a (i : Fin n) (t : (M.atShape ((globes n).upper i)).X a),
    (F a).has i t ↔ Fixed (pair n i) (q a) t

theorem valid (r : Detects q F) (a) : ((F a).valid (Y a)).has (q a).plain :=
  fun i t m => ((r a i t).mp m).marked


variable {N : System A.next (site n)} {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {x y z : A.X a}
open Labels.Joint (individual edge)

theorem closed (D : FamilyOf N) (c : ∀ a, CompleteSegal (T a))
    (r : Detects (individual p) D) (a) : Labels.Arrays.Closed h D a := by
  intro i x y z s t u v
  exact (r _ i _).mpr (fixed_product p (c a) ((r _ i _).mp u) ((r _ i _).mp v))

theorem deeper (D : FamilyOf N) (r : Detects (individual p) D)
    (a : B) (i : Fin n) (t : String N a (susp ((globes n).upper i))) :
    (Tower.lift h D a).has i.succ t ↔ Fixed (pair (n+1) i.succ) (p a) t := by
  obtain ⟨x,y,t,rfl⟩ := String.as_bead (N := N) (x := (globes n).upper i) t
  exact (r _ i t).trans (fixed_bead (b := bd x y) (pair n i) (p a) t).symm

end
end WeakUnits.Cells.Native.Recognition
