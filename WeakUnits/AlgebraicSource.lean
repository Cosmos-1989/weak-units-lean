module
public import WeakUnits.IntrinsicSection
public import WeakUnits.DiagramInverses

@[expose] public section

/-! # Strict structures defined solely by cells, products and the tests of Section 14 -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun OnDiagrams DiagramInverses Zigzag)
open Rewriting.Construction.Tower.Replacement
open Native.FourNerve
noncomputable section

open StrictMap

def source : Relative.{1,0} where
  Obj := {A : Four.{0} // Intrinsic A}
  Hom A B := {f : StrictMap A.val B.val // Unital f}
  one A := ⟨ident A.val,unital_id _⟩
  mul f g := ⟨f.val.seq g.val,unital_seq f.property g.property⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Weak f.val

def toRecursive : RelFun source withHoms where
  obj A := ⟨⟨A.val,A.property.recursive.coherent⟩,A.property.recursive.comparisons⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def fromRecursive : RelFun withHoms source where
  obj A := ⟨A.val.val,intrinsic_objects A⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

theorem inverse : DiagramInverses toRecursive fromRecursive :=
  ⟨fun _ _ => .refl _,.refl _⟩

theorem laws : Rezk.WeakLaws source where
  compose := by
    intro A B C f g k l
    exact weak_seq C.property.recursive.coherent k l
  cancel := by
    intro A B C f g k l
    exact weak_cancel k l

theorem ids (A : source.Obj) : source.weak (source.one A) :=
  weak_id A.property.recursive.coherent

end
end WeakUnits.Cells.Algebraic
