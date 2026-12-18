module
public import WeakUnits.LabellingFibres

@[expose] public section

/-! # Displaying all next-level targets by the actual fixed hom presheaves -/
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

open Pasting.Degeneracy (Full)
open Outer (CompleteFamily CompleteSegal)
open Boundary (under)
variable {X : Pre (theta (n+1))} {Z : Simp} {R : Boundary (restrict (site (n+1)) X) Z}
    (v : Values (M.select G h) X)

abbrev nextT (e : A.Ends) := M.target G h v e.src e.tgt
abbrev nextMap (e : A.Ends) : Mor (G.diagrams e) (restrict (site n) (M.nextT G h v e)) :=
  M.homLabel G h v e.src e.tgt

def displayed (R : Boundary (restrict (site (n+1)) X) Z) :
    Display (n := n) (X := under X) R.suspended (M.down G h v) (M.nextMap G h v) where
  proj e := Outer.Action.forget (M.tip G h v e.src) (M.tip G h v e.tgt)
  full _ := Outer.Transport.full_pair _ _
  agree _ x _ :=
    (X.obj (susp x)).constant_zero _

def nextMarks (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))
    (e : A.Ends) : Marking (globes n) (G.diagrams e) where
  has j t := (D e.wall).has j.succ (M.suspendGrid G h e t)

theorem upwards (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a)) :
    M.Raised G h D (M.nextMarks G h D) := fun _ _ _ a => a

variable {M G h v p} (ds : Display R v p)

theorem value_tip (a : B) (x : A.X a) :
    ((ds.proj a).val (pt (theta n))).app (M.pointAt G h p x) = M.tip G h v x :=
  ds.agree _ _ (M.nodeGrid G h x)

variable (cf : CompleteFamily R)

include cf in
theorem lift_hom (e : A.Ends) (x : (theta n).Obj) {r : Nat}
    (t : ((M.nextT G h v e).obj x).obj r) :
    ∃ a, ((ds.proj e.wall).val (susp x)).app a = t.val := by
  let y := M.pointAt G h p e.src
  apply Outer.Transport.lift_at_source (S := Support.thetaSystem n) (ds.proj e.wall) cf.good (ds.full e.wall)
    x t.val ((ob (T e.wall)).constant y r)
  exact t.property.1.trans ((congrArg (fun z => (ob X).constant z r)
    (value_tip ds e.wall e.src).symm).trans
      (((ds.proj e.wall).val _).natural (Pasting.Arrow.drop r) y).symm)

end Mark
end
end Family
end WeakUnits.Cells
