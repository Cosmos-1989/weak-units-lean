module
public import WeakUnits.GridUnitPaths

@[expose] public section

/-! # The lifted product presentation covers every chosen outer identity -/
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

open Pasting.Arc (atEnd)
open Theta.Positive.Row (CoversUnits)
open Unital.Change (Labels)

theorem tag_val (x : (ob (M.changed G h l p)).obj 0) :
    x.val = (fun i => M.pointAt G h p (x.tag 0 0 i)) := by
  let U := jointTarget (T := T) l
  have a : (atV U (pt (theta n)) 0).app x.val = x.val :=
    (congrArg (fun z => (U.act z).app x.val) (vertex_pt (C := theta n))).trans (U.ident _)
  exact a.symm.trans ((x.atTag 0 0).symm.trans ((ob U).constant_zero _))

theorem covers (z : M.RepresentsUnits G h p D) :
    CoversUnits (M.jointMarks G h l D) (M.liftMap G h l p) := by
  intro x
  let v := x.tag 0 0
  have s (i : I) := z (l i) (v i)
  let a (i : I) := M.loopGrid G h (v i) (s i).choose
  have w (i : I) := (s i).choose_spec.2
  let t : (arr (M.changed G h l p)).obj 1 :=
    ⟨fun i => (w i).choose,fun _ _ => v,
      fun _ j => funext fun i => ((w i).choose_spec.2.2 j).symm⟩
  refine ⟨a,fun i => (s i).choose_spec.1,?_⟩
  have u : atEnd t 0 = ((M.liftMap G h l p).val (susp (theta n).pt)).app a := by
    exact Labels.ext (funext fun i => (w i).choose_spec.1)
      (fun _ j => funext fun i => (M.both_tags G h (v i) (s i).choose j).symm)
  have b : atEnd t 1 = (Outer.one (M.changed G h l p)).app x := by
    apply Labels.ext
    · exact (funext fun i => (w i).choose_spec.2.1).trans
        (congrArg (Outer.one (jointTarget (T := T) l)).app (M.tag_val G h l p x).symm)
    intro i j
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  exact (congrArg (arr (M.changed G h l p)).cls u).symm.trans
    ((Pasting.Arc.same t).trans (congrArg (arr (M.changed G h l p)).cls b))

end Mark
end
end Family
end WeakUnits.Cells
