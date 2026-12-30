module
public import WeakUnits.FreshFullPresentations
public import WeakUnits.LocalOrdinaryColimits
public import WeakUnits.LocalPairAttachment
public import WeakUnits.ExcisionIntermediate

@[expose] public section

/-! # The principal stage on the two ordinary colimits for a pure term -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Strings Collapse Rect Attachment
open Ordinary Bar
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv SimpIso)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
    {p : Cell P} {x y : (siteCat n).Obj}
namespace Step
variable (A : Step p)
open LocalPair (rim comparison excision label_name)

abbrev collected := LocalPair.total A.smaller
abbrev boundaryPart : Part A.collected := rim A.smaller

def tip := LocalPair.name A.topCell A.new_top

theorem tip_value : (comparison A.smaller).map.app A.tip = A.topCell :=
  label_name A.topCell A.new_top

def localStage : Stage A.boundaryPart :=
  (excision A.smaller).stage A.stage A.tip_value

theorem local_proper : A.localStage.Proper (system n) :=
  (excision A.smaller).proper A.stage A.tip_value A.proper

theorem local_boundary :
    A.localStage.sphere = (bound n).sk (peak n) :=
  ((excision A.smaller).principal_cut A.stage A.tip_value).trans A.boundary

def localIndex : Ordinary.Fun A.localStage.punctured (presentations p) :=
  Bar.seq ((excision A.smaller).indices A.stage A.tip_value) A.decode

noncomputable def restoreIndex : Ordinary.Fun (presentations p) A.localStage.punctured :=
  Bar.seq A.encode ((excision A.smaller).enlarged A.tip_value).backward

theorem local_restore :
    Bar.seq A.localIndex A.restoreIndex = Bar.ident A.localStage.punctured :=
  ((excision A.smaller).enlarged A.tip_value).left_index

theorem restore_local :
    Bar.seq A.restoreIndex A.localIndex = Bar.ident (presentations p) :=
  congrArg (fun k => Bar.seq (Bar.seq A.encode k) A.decode)
    ((excision A.smaller).enlarged A.tip_value).right_index

noncomputable def localNerve :
    SimpIso (nerve A.localStage.punctured) (nerve (presentations p)) :=
  ⟨induced A.localIndex,induced A.restoreIndex,
    fun t => congrArg (fun k => (induced k).app t) A.local_restore,
    fun t => congrArg (fun k => (induced k).app t) A.restore_local⟩

end Step
end
end WeakUnits.Theta.Positive.PureSite.Term
