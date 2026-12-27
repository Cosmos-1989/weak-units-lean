module
public import WeakUnits.FourTowerCategory

@[expose] public section

/-! # Agreement of the realization functors after identifying the two sources -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

open Rewriting.Construction.Tower.Replacement (withHoms recursive_source models realizationFunctor)
open Ordinary (RelFun)
open Native.Globular (Arrow)
variable {A B C : withHoms.Obj}

open Realization (send)

theorem same_action {n} {P Q : Space (site n)}
    {L M : Marking (globes n) P} {N R : Marking (globes n) Q}
    (i : L = M) (j : N = R) (u : Marking.Hom L N) (v : Marking.Hom M R)
    (w : u.map = v.map) : HEq (send u) (send v) := by
  cases i
  cases j
  exact heq_of_eq (congrArg send (Marking.Hom.ext w))

theorem morphism_action (p : withHoms.Hom A B) :
    HEq (morphism p).send (action p.property) := by
  have e := (marked_iff (p := p.val) (recursive_source A) (recursive_source B)).mpr p.property
  have x : (morphism p).send = Tower.Strict.Marked.action e .unit :=
    Arrow.send_pack (X := object A) (Y := object B) (u := strict p.val) e
  exact HEq.trans (heq_of_eq x) (same_action (recursive_source A).marks (recursive_source B).marks
    (Labels.arrowAt e .unit) (marked p.property) (on_tower p.val))

theorem realization_eq : toTower.follow (Globular.realization 4) = realizationFunctor :=
  Rezk.Kan.Selected.eq _ _ (funext fun A => Subtype.ext (recursive_source A).real)
    (fun p => morphism_action p)

end
end WeakUnits.Cells.Native.FourNerve
