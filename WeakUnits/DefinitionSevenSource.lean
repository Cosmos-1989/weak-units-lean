module
public import WeakUnits.RecursiveOrdinaryDK
public import WeakUnits.AlgebraicSource
public import WeakUnits.RelativeIsomorphism

@[expose] public section

/-! # The relative category in Definition 7.1 without chosen data -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
abbrev Structure := {U : Four.{0} // Recursive U}
abbrev Arrow (A B : Structure) := {f : StrictMap A.val B.val // UpToUnits A.property B.property f}

def id (A : Structure) : Arrow A A :=
  ⟨.ident _,(A.property.upTo_iff_unital _ _).mpr (StrictMap.unital_id _)⟩

def seq {A B C : Structure} (f : Arrow A B) (g : Arrow B C) : Arrow A C :=
  ⟨f.val.seq g.val,(A.property.upTo_iff_unital _ _).mpr
    (StrictMap.unital_seq f.property.unital g.property.unital)⟩

/-- Weak units exist recursively. An arrow preserves them up to
equivalence in each realized hom, and weakness uses the functor on the
ordinary category of classes and the maps of realized homs. -/
def source : Relative.{1,0} where
  Obj := Structure
  Hom := Arrow
  one := id
  mul := seq
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := f.property.DwyerKan

theorem ids (A : source.Obj) : source.weak (source.one A) :=
  (id A).property.weak.mpr (StrictMap.weak_id A.property.coherent)

theorem laws : Rezk.WeakLaws source where
  compose := by
    intro A B C f g k l
    exact (seq f g).property.weak.mpr
      (StrictMap.weak_seq C.property.coherent (f.property.weak.mp k) (g.property.weak.mp l))
  cancel := by
    intro A B C f g k l
    exact f.property.weak.mpr
      (StrictMap.weak_cancel (g.property.weak.mp k) ((seq f g).property.weak.mp l))

end
end WeakUnits.Cells.DefinitionSeven
