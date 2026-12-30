module
public import WeakUnits.PureLocalPair
public import WeakUnits.SubstitutionObstruction

@[expose] public section

/-! # The obstruction calculated on the two ordinary colimits agrees under excision -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Strings Collapse Rect Attachment
open Ordinary Bar
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv SimpIso)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
    {p : Cell P} {x y : (siteCat n).Obj}
namespace Step
variable (A : Step p)
open LocalPair (rim comparison excision)
open Stage.Intermediate (unpack)
variable {Y : Pre (siteCat n)} {K : Simp} {U : Pasting.Sub K}
    (d : Problem A.smaller Y U)

abbrev pairProblem := (comparison A.smaller).pull d

noncomputable def pairSolutions : SimpIso d.solutions (A.pairProblem d).solutions :=
  LocalPair.solutionIso d

abbrev pairChoices := Stage.Intermediate.choices A.localStage (A.pairProblem d)

noncomputable def pairChoiceIso :
    SimpIso (Stage.Intermediate.choices A.stage d) (A.pairChoices d) :=
  (excision A.smaller).intermediateIso A.stage A.tip_value d

def pairTargetIso : SimpIso (A.stage.target d) (A.localStage.target (A.pairProblem d)) :=
  (excision A.smaller).onGlobe A.stage A.tip_value d

noncomputable def fromPair (v : (A.pairChoices d).obj 0) :
    Map (nerve (presentations p)) (A.stage.target d) :=
  (A.localNerve.inv.thenMap (Stage.Intermediate.obstruction v)).thenMap (A.pairTargetIso d).inv

theorem fromPair_eq (u : (Stage.Intermediate.choices A.stage d).obj 0) :
    A.fromPair d ((A.pairChoiceIso d).to.app u) =
      A.atNerve d ((unpack A.stage d).app u) := by
  have eq := (excision A.smaller).intermediate_obstruction A.stage A.tip_value d u
  refine (congrArg (fun z => (A.localNerve.inv.thenMap z).thenMap (A.pairTargetIso d).inv) eq).trans ?_
  apply Map.ext
  intro m t
  refine ((A.pairTargetIso d).left _).trans ?_
  let H := (excision A.smaller).enlarged A.tip_value
  exact congrArg (fun k => (Stage.Intermediate.obstruction u).app
    ((t.post A.encode).post k)) H.right_index

theorem fromPair_inverse (v : (A.pairChoices d).obj 0) :
    A.fromPair d v =
      A.atNerve d ((unpack A.stage d).app ((A.pairChoiceIso d).inv.app v)) := by
  rw [← fromPair_eq,(A.pairChoiceIso d).right]

end Step
end
end WeakUnits.Theta.Positive.PureSite.Term
