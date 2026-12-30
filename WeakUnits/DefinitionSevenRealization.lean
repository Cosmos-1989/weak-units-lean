module
public import WeakUnits.DefinitionSevenIsomorphism
public import WeakUnits.FixedPresentation

@[expose] public section

/-! # One realization and a strict inverse functor on the recursive source -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Theta.Direct (spaces space_laws space_ids)
open Tamsamani (DetectsWeak)
open Theta.Positive
def realize : RelFun source (spaces 4) := toCellular.follow Theta.Direct.forward

def choose : RelFun (spaces 4) source := Theta.Direct.backward.follow fromCellular

theorem value (A : source.Obj) : (realize.obj A).val = real A.val := rfl

theorem arrow {A B : source.Obj} (f : source.Hom A B) :
    realize.map f = action f.property.unital := rfl

theorem detects : DetectsWeak realize ∧ DetectsWeak choose := by
  constructor
  · intro A B f
    exact (Theta.Direct.detects.1 (toCellular.map f)).trans f.property.weak.symm
  intro A B f
  exact (choose.map f).property.weak.trans (Theta.Direct.detects.2 f)

theorem inverse : DiagramInverses realize choose :=
  diagrams.comp Theta.Direct.diagrams

theorem localization : Ordinary.LocalizedInverses realize choose :=
  inverse.localize_both laws (space_laws 4) ids (space_ids 4)

theorem source_comparison : Ordinary.LocalizedInverses toCellular fromCellular :=
  diagrams.localize_both laws Algebraic.laws ids Algebraic.ids

theorem isWeak {A B : source.Obj} (f : source.Hom A B) :
    source.weak f ↔ ∀ t, Pasting.HEquiv ((realize.map f).val t) :=
  (detects.1 f).symm.trans
    (Theta.Direct.weak_iff (X := realize.obj A) (Y := realize.obj B) (realize.map f))

end
end WeakUnits.Cells.DefinitionSeven
