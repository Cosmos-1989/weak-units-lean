module
public import WeakUnits.StrictRoofComposition

@[expose] public section

/-! # The category of strict roofs modulo homotopy on the canonical pullback -/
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

def relations (A B : source.Obj) : Setoid (Roof A B) where
  r := Same
  iseqv := ⟨fun r => (equal_iff r r).mp rfl,
    fun {r s} h => (equal_iff s r).mp ((equal_iff r s).mpr h).symm,
    fun {r s t} h k => (equal_iff r t).mp (((equal_iff r s).mpr h).trans ((equal_iff s t).mpr k))⟩

abbrev Classes (A B : source.Obj) := Quotient (relations A B)

def read : Classes A B → source.loc.Hom A B :=
  Quotient.lift value (fun r s e => (equal_iff r s).mpr e)

theorem bijective (A B : source.Obj) :
    Function.Injective (@read A B) ∧ Function.Surjective (@read A B) := by
  constructor
  · intro a b
    exact Quotient.inductionOn₂ a b fun r s h => Quotient.sound ((equal_iff r s).mp h)
  · intro z
    obtain ⟨r,h⟩ := surjective A B z
    exact ⟨Quotient.mk _ r,h⟩

def id (A : source.Obj) : Classes A A := Quotient.mk _ (arrow (source.one A))

def mul : Classes A B → Classes B C → Classes A C :=
  Quotient.lift₂ (fun r s => Quotient.mk _ (r.comp s))
    (fun _ _ _ _ h k => Quotient.sound (congr h k))

theorem read_id (A : source.Obj) : read (id A) = source.loc.one A := arrow_value _
theorem read_mul (a : Classes A B) (b : Classes B C) :
    read (mul a b) = source.loc.mul (read a) (read b) :=
  Quotient.inductionOn₂ a b comp_value

def category : Ordinary.Category.{1,1} where
  Obj := source.Obj
  Hom := Classes
  one := id
  mul := mul
  left {A B} a := (bijective A B).1 (by rw [read_mul,read_id]; exact source.loc.left _)
  right {A B} a := (bijective A B).1 (by rw [read_mul,read_id]; exact source.loc.right _)
  assoc a b c := Quotient.inductionOn₃ a b c fun r s t => Quotient.sound (assoc r s t)

end Roof
end
end WeakUnits.Cells.DefinitionSeven
