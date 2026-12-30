module
public import WeakUnits.PureRoofHomotopy

@[expose] public section

/-! # A path criterion for equality of strict roofs in every pure presentation -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta.Indexed (CoversAll)
open Native.FourNerve
noncomputable section
variable {A B C D : source.Obj}
open Ordinary (Relative UnitArrow)
open Theta.Direct (spaces weak_iff)
open Theta.Positive (Related)
open Theta.Direct.Local (same_iff representative represents_unit)

namespace Roof
open Theta Theta.Site Theta.Indexed Theta.Positive Theta.Positive.PureSite
open Cells.Native Cells.Native.Levels
open Pasting.Arc (atEnd)

/-- The two legs used in the comparison are fixed by the two roofs. -/
def PathTest (r s : Roof A B) {Z : Pre (siteCat 4)}
    (v : AtThree.FullLabels B.val Z) : Prop :=
  ∃ h : (chartSpace (common r s).src.val Z).obj 1,
    atEnd h 0 = (on₄ (source.mul (common r s).fst r.right).val).seq v ∧
    atEnd h 1 = (on₄ (source.mul (common r s).snd s.right).val).seq v

theorem path_iff (r s : Roof A B) {Z : Pre (siteCat 4)}
    {u : Presents (real B.val) Z} {v : AtThree.FullLabels B.val Z}
    (e : InducesLabel u v (Transform.id _)) :
    r.value = s.value ↔ PathTest r s v :=
  (equal_iff r s).trans ((strict_equal _ _).symm.trans (pure_arrows _ _ e))

abbrev canonical (B : source.Obj) := Presents.canonical (is_complete B.val).fibrant

abbrev label (B : source.Obj) :=
  Classified.restricted (PureSquare.readMap (A := B.val) (Transform.id (real B.val))) (canonical B)

theorem path_test (r s : Roof A B) : r.value = s.value ↔ PathTest r s (label B) :=
  path_iff r s (u := canonical B) rfl

end Roof
end
end WeakUnits.Cells.DefinitionSeven
