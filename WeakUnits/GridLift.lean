module
public import WeakUnits.GridObjects

@[expose] public section

/-! # The positive row map lifted to the chosen discrete object set -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

open Outer (ob arr dom cod one)
open Unital.Change (chosen obj forget atV)
open Disks (globes)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)}

abbrev changed := obj (M.choice G h l p)

theorem vertex_value (t : (((M.select G h).diagrams a).obj R).obj r) (j : Fin (R.len+1)) :
    (ob (T a)).constant (M.pointAt G h p (M.vertexAt G h (R := R) t j)) r =
      (atV (T a) R j).app (((p a).val R).app t) := by
  let f := Strings.vertex R j.val (Nat.le_of_lt_succ j.isLt)
  have e : M.nodeGrid G h (r := r) (M.vertexAt G h (R := R) t j) =
      (((M.select G h).diagrams a).act f (vertex_mem (site n) _ _)).app t :=
    Subtype.ext (M.node_eq G h _)
  exact (((p a).val _).natural (Arrow.drop r)
    (M.nodeGrid G h (M.vertexAt G h (R := R) t j))).symm.trans
      ((congrArg ((p a).val _).app e).trans ((p a).natural f (vertex_mem _ _ _) t))

def jointMap : Mor (M.selected G h l) (restrict (site (n+1)) (jointTarget (T := T) l)) :=
  productMap (fun i => p (l i))

def liftMap : Mor (M.selected G h l) (restrict (site (n+1)) (M.changed G h l p)) where
  val S :=
    { app := fun t =>
        ⟨((M.jointMap G h l p).val S).app t,fun _ j i => M.vertexAt G h (R := S) (t i) j,
          fun _ j => funext fun i => M.vertex_value G h p (R := S) (t i) j⟩
      natural := fun u t => Unital.Change.Labels.ext
        (((M.jointMap G h l p).val S).natural u t) (fun _ _ => rfl) }
  natural f u t := Unital.Change.Labels.ext ((M.jointMap G h l p).natural f u t)
    (fun _ j => funext fun i => M.vertex_act G h f u (t i) j)

theorem forget_lift : Theta.Positive.Row.label (M.liftMap G h l p)
    (forget (M.choice G h l p)) = M.jointMap G h l p := rfl

theorem lift_tag (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r) :
    (((M.liftMap G h l p).val (block k x)).app (M.assembleGrid G h l s v)).tag 0 = s :=
  funext fun j => funext fun i => M.vertex_slot G h l s v i j

end Mark
end
end Family
end WeakUnits.Cells
