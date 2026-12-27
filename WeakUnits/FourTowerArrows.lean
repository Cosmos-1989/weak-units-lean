module
public import WeakUnits.FourTowerObjects

@[expose] public section

/-! # Flattening strict maps of four-stage towers, with both inverse laws -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

abbrev MapOf (U V : Four.{0}) :=
  Tower.Strict (FaceMap.ident initial) (tower U) (tower V)

def flatten (q : MapOf U V) : StrictMap U V :=
  let t := q.encode
  ⟨t.1.val .unit,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩

theorem flatten_strict (p : StrictMap U V) : flatten (strict p) = p := rfl

theorem strict_flatten (q : MapOf U V) : strict (flatten q) = q :=
  Tower.Strict.decode_encode q

theorem strict_injective : Function.Injective (strict (U := U) (V := V)) :=
  fun _ _ e => congrArg flatten e

theorem strict_onto : Function.Surjective (strict (U := U) (V := V)) :=
  fun q => ⟨flatten q,strict_flatten q⟩

theorem flatten_id (U : Four.{0}) :
    flatten (Tower.Strict.ident (tower U)) = StrictMap.ident U := rfl

theorem flatten_seq (p : MapOf U V) (q : MapOf V W) :
    flatten (p.seq q) = (flatten p).seq (flatten q) := by
  apply strict_injective
  rw [strict_seq,strict_flatten,strict_flatten]
  exact strict_flatten _

end
end WeakUnits.Cells.Native.FourNerve
