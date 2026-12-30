module
public import WeakUnits.StrictRoofEquality

@[expose] public section

/-! # Composition by strict pullback and its class in the localization -/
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

def arrow (f : source.Hom A B) : Roof A B :=
  ⟨A,source.one A,f,CoversAll.identity A.val⟩

theorem arrow_value (f : source.Hom A B) : (arrow f).value = source.embed.map f :=
  ((arrow f).eq_iff _).mpr (source.loc.left _)

def comp (r : Roof A B) (s : Roof B C) : Roof A C :=
  let P := pullback r.right s.left s.cover
  ⟨P.src,source.mul P.fst r.left,source.mul P.snd s.right,P.covers.comp r.cover⟩

theorem comp_value (r : Roof A B) (s : Roof B C) :
    (r.comp s).value = source.loc.mul r.value s.value := by
  let P := pullback r.right s.left s.cover
  have k := Relative.refine_comm r.comm P.fst
  apply ((r.comp s).eq_iff _).mpr
  change source.loc.mul (source.embed.map (source.mul P.fst r.left))
    (source.loc.mul r.value s.value) = source.embed.map (source.mul P.snd s.right)
  erw [← source.loc.assoc,k,P.comm]
  exact Relative.refine_comm s.comm P.snd

theorem congr {r u : Roof A B} {s v : Roof B C} (h : r.Same u) (e : s.Same v) :
    (r.comp s).Same (u.comp v) := by
  apply (equal_iff _ _).mp
  rw [comp_value,comp_value,(equal_iff _ _).mpr h,(equal_iff _ _).mpr e]

theorem assoc (r : Roof A B) (s : Roof B C) (t : Roof C D) :
    ((r.comp s).comp t).Same (r.comp (s.comp t)) := by
  apply (equal_iff _ _).mp
  rw [comp_value,comp_value,comp_value,comp_value]
  exact source.loc.assoc _ _ _

end Roof
end
end WeakUnits.Cells.DefinitionSeven
