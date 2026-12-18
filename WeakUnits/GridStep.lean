module
public import WeakUnits.GridUnitCover

@[expose] public section

/-! # The inductive step for marked realization with simultaneous products -/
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

variable {Y : A.Ends → Pre (theta n)}
    (q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b)))
    (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))
    (E : ∀ e, Marking (globes n) (G.diagrams e))
open Theta.Positive.Row (Columns Decomposition)
open Outer (CompleteSegal)

def HasPoints := ∀ a (x : (ob (C := theta n) (T a)).obj 0), ∃ v, M.pointAt G h p (a := a) v = x

theorem local_onto (c : ∀ a, CompleteSegal (T a)) (w : M.HasPoints G h p) :
    Realization.Local (n := n+1) (forget (M.choice G h l p)) := by
  apply Unital.Change.local_cover
    (Assembly.complete (fun i => c (l i))).fibrant _ (Pasting.discrete_kan _)
  intro x
  let v : Points A l := fun i => (w (l i) (x i)).choose
  have u : (M.choice G h l p).app (m := 0) v = x :=
    ((ob (jointTarget (T := T) l)).constant_zero _).trans (funext fun i => (w (l i) (x i)).choose_spec)
  exact (congrArg (M.choice G h l p).saturation.has u).mp ((M.choice G h l p).sat _)

theorem step (b : M.Fibres G h p q) (c : ∀ a, CompleteSegal (T a))
    (a : ∀ x, ((D x).valid (T x)).has (p x).plain)
    (w : M.HasPoints G h p) (u : M.RepresentsUnits G h p D) (g : M.Raised G h D E)
    (z : Assembly.stable E q) : Assembly.stable D p := by
  intro I l
  have y := Assembly.valid_product (fun i => D (l i)) (fun i => p (l i))
    (fun i => a (l i)) (fun i => c (l i))
  exact ⟨y,Theta.Positive.Row.from_rows (M.jointMarks G h l D) (M.liftMap G h l p)
    (forget (M.choice G h l p)) y (M.covers G h l p D u) (M.local_onto G h l p c w)
    (M.decompose G h l p q D E b c g z)⟩

end Mark
end
end Family
end WeakUnits.Cells
