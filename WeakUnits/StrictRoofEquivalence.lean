module
public import WeakUnits.StrictRoofCategory

@[expose] public section

/-! # The strict roof category computes the ordinary localization in Theorem 1.2 -/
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

def toWords : Ordinary.Fun category source.loc where
  obj X := X
  map x := read x
  one := read_id
  mul := read_mul

theorem equivalence : Ordinary.Equivalence toWords :=
  ⟨bijective,fun x => ⟨x,⟨.refl _⟩⟩⟩

def fromSource : Ordinary.Fun source.toCategory category where
  obj X := X
  map f := Quotient.mk _ (arrow f)
  one _ := rfl
  mul {A B C} f g := (bijective A C).1 (by
    change (arrow (source.mul f g)).value = ((arrow f).comp (arrow g)).value
    rw [arrow_value,comp_value,arrow_value,arrow_value]
    exact source.embed.mul _ _)

theorem commutes (f : source.Hom A B) :
    toWords.map (fromSource.map f) = source.embed.map f := arrow_value f

theorem iso_iff (r : Roof A B) :
    UnitArrow (A := source.loc) r.value ↔ source.weak r.right := by
  constructor
  · intro h
    apply saturated
    unfold Relative.BecomesUnit
    rw [← r.comm]
    obtain ⟨y,a,b⟩ := h
    let w : Ordinary.Iso source.loc A B := ⟨r.value,y,a,b⟩
    let t := (source.invert r.left (dk_of_cover r.cover)).trans w
    exact ⟨t.inv,t.unit,t.counit⟩
  · intro h
    let t := (source.invert r.left (dk_of_cover r.cover)).symm.trans (source.invert r.right h)
    exact ⟨t.inv,t.unit,t.counit⟩

theorem realizes (z : source.loc.Hom A B) :
    ∃ r : Roof A B, r.value = z ∧
      (UnitArrow (A := source.loc) z ↔ source.weak r.right) := by
  obtain ⟨r,rfl⟩ := surjective A B z
  exact ⟨r,rfl,r.iso_iff⟩

end Roof
end
end WeakUnits.Cells.DefinitionSeven
