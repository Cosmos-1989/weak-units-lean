module
public import WeakUnits.JointArrays

@[expose] public section

/-! # Lifting a family of labels to a target with discrete object names -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}

    {h : d < directions} {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

namespace Joint
open Family.Mark (Tags Points bounds jointTarget UnitPath)
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along slice)
open Theta.Positive.Rect (block)
open Pasting (Simp Arrow HEquiv)
open Outer (arr dom cod one)
open Unital.Change (chosen obj forget atV)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)} {U : FamilyOf (n := n+1) (extend h N)}

def choice : Pasting.Map (Pasting.discrete (Points A l)) (ob (C := theta n) (jointTarget (T := T) l)) :=
  chosen (X := jointTarget (T := T) l) (fun v i => point (p (l i)) (v i))

abbrev changed := obj (choice l p)

def tag (v : String N a R) (j : Fin (R.len+1)) := v.node j.val (Nat.le_of_lt_succ j.isLt)

theorem value (v : String N a R) (j : Fin (R.len+1)) (r : Nat) :
    (ob (C := theta n) (T a)).constant (point (p a) (tag v j)) r =
      (atV (T a) R j).app (((p a).val R).app (m := r) v) := by
  let f := Strings.vertex R j.val (Nat.le_of_lt_succ j.isLt)
  have e : String.point N (tag v j) = v.along h f (vertex_mem (site n) _ _) :=
    String.ext (fun _ _ => rfl) fun j => Fin.elim0 j
  exact (Labels.constant (p a) _ r).symm.trans
    ((congrArg (((p a).val _).app (m := r)) e).trans
      ((p a).natural f (vertex_mem (site n) _ _) v))

def jointMap : Mor (joint N l h) (restrict (site (n+1)) (jointTarget (T := T) l)) :=
  productMap (fun i => p (l i))

def lift : Mor (joint N l h) (restrict (site (n+1)) (changed l p)) where
  val R :=
    { app := fun t =>
        ⟨((jointMap l p).val R).app t,fun _ j i => tag (t i) j,
          fun _ j => funext fun i => value p (t i) j _⟩
      natural := fun u t => Unital.Change.Labels.ext
        (((jointMap l p).val R).natural u t) (fun _ _ => rfl) }
  natural f u t := Unital.Change.Labels.ext ((jointMap l p).natural f u t) (fun _ _ => rfl)

theorem forget_lift : Theta.Positive.Row.label (lift l p)
    (forget (choice l p)) = jointMap l p := rfl

abbrev source (k : Nat) := slice (changed l p) k
abbrev targetH (b : A.Ends) := room b (p b.wall)
abbrev target (k : Nat) :=
  fullSum (fun s : Tags A l k => fullProd (fun w => targetH p (bounds l s w)))

end Joint

end Labels
end Native
end
end WeakUnits.Cells
