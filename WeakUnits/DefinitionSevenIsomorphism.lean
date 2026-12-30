module
public import WeakUnits.DefinitionSevenSource

@[expose] public section

/-! # The recursive and cellwise presentations are isomorphic over strict maps -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
def toCellular : RelFun source Algebraic.source where
  obj A := ⟨A.val,A.property.intrinsic⟩
  map f := ⟨f.val,f.property.unital⟩
  one _ := rfl
  mul _ _ := rfl
  weak f := f.property.weak.mp

def fromCellular : RelFun Algebraic.source source where
  obj A := ⟨A.val,A.property.recursive⟩
  map {A B} f := ⟨f.val,(A.property.recursive.upTo_iff_unital B.property.recursive _).mpr f.property⟩
  one _ := rfl
  mul _ _ := rfl
  weak {A B} f := by
    have m := (A.property.recursive.upTo_iff_unital B.property.recursive _).mpr f.property
    exact m.weak.mpr

theorem to_from : toCellular.follow fromCellular = .identity source := rfl

theorem from_to : fromCellular.follow toCellular = .identity Algebraic.source := rfl

theorem isomorphism : Rezk.Kan.RelativeIso toCellular where
  injective {_ _} e := congrArg fromCellular.obj e
  surjective A := ⟨fromCellular.obj A,rfl⟩
  faithful {A B} _ _ e := congrArg (fromCellular.map (a := toCellular.obj A)
    (b := toCellular.obj B)) e
  full f := ⟨fromCellular.map f,rfl⟩
  reflects f := f.property.weak.mpr

theorem diagrams : DiagramInverses toCellular fromCellular :=
  ⟨fun _ _ => .refl _,.refl _⟩

end
end WeakUnits.Cells.DefinitionSeven
