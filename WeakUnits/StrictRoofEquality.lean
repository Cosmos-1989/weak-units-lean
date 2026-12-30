module
public import WeakUnits.DefinitionSevenRoofs

@[expose] public section

/-! # Equality after one explicit common strict refinement -/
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

theorem equal_on (r s : Roof A B) (a : source.Hom C r.src) (b : source.Hom C s.src)
    (m : CoversAll a.val) (e : source.mul a r.left = source.mul b s.left) :
    r.value = s.value ↔ Related (realize.map (source.mul a r.right))
      (realize.map (source.mul b s.right)) := by
  have l := Relative.refine_comm r.comm a
  have t := Relative.refine_comm s.comm b
  have w : source.weak (source.mul a r.left) := dk_of_cover (m.comp r.cover)
  rw [← strict_equal,← l,← t,← e]
  exact ⟨fun h => congrArg (fun z => source.loc.mul (source.embed.map (source.mul a r.left)) z) h,
    fun h => Relative.cancel_left w h⟩

abbrev common (r s : Roof A B) := pullback r.left s.left s.cover

/-- The test uses only actual maps. Its right side does not mention
words in a localization or quantify over possible choices of refinement. -/
def Same (r s : Roof A B) : Prop :=
  Related (realize.map (source.mul (common r s).fst r.right))
    (realize.map (source.mul (common r s).snd s.right))

theorem equal_iff (r s : Roof A B) : r.value = s.value ↔ Same r s :=
  equal_on r s _ _ (common r s).covers (common r s).comm

theorem two_covers (r s : Roof A B) :
    CoversAll (common r s).fst.val ∧ CoversAll (common r s).snd.val :=
  ⟨(common r s).covers,(common r s).covers_right r.cover⟩

end Roof
end
end WeakUnits.Cells.DefinitionSeven
