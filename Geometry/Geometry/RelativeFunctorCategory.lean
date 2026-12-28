module
public import Geometry.CylinderDiagramSections
public import WeakUnits.StrictDiagramLocalizations

@[expose] public section

/-! # Relative functors as a full subcategory of the mathlib functor category -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

/-- Any prescribed collection of arrows in the index is allowed. -/
def shape (W : MorphismProperty J) : Relative.{0,0} where
  toCategory := read J
  weak f := W f

def preserves (W : MorphismProperty J) (C : Relative.{1,0}) : ObjectProperty (J ⥤ Base C) :=
  fun A => ∀ ⦃x y : J⦄ (f : x ⟶ y), W f → weak C (A.map f)

abbrev Models (W : MorphismProperty J) (C : Relative.{1,0}) :=
  (preserves W C).FullSubcategory

def pointwise (W : MorphismProperty J) (C : Relative.{1,0}) :
    MorphismProperty (Models W C) := fun _ _ t => ∀ x : J, weak C (t.hom.app x)

def relative (W : MorphismProperty J) (C : Relative.{1,0}) : Relative.{1,0} where
  toCategory := read (Models W C)
  weak t := pointwise W C t

variable {W : MorphismProperty J}

def encode (A : Models W C) : RelFun (shape W) C where
  toFun := sourceData A.obj
  weak _ h := A.property _ h

def decode (A : RelFun (shape W) C) : Models W C :=
  ⟨sourceFunctor (C := C) A.toFun, fun _ _ _ h => A.weak _ h⟩

def encodeMap {A B : Models W C} (a : A ⟶ B) :
    Ordinary.Diagrams.Arrow (encode A) (encode B) where
  app x := a.hom.app x
  natural f := a.hom.naturality f

def decodeMap {A B : RelFun (shape W) C} (a : Ordinary.Diagrams.Arrow A B) :
    decode A ⟶ decode B :=
  ObjectProperty.homMk ⟨a.app,fun _ _ f => a.natural f⟩

def parse (W : MorphismProperty J) (C : Relative.{1,0}) :
    RelFun (relative W C) (Ordinary.Diagrams.category (shape W) C) where
  obj A := encode A
  map a := encodeMap a
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def write (W : MorphismProperty J) (C : Relative.{1,0}) :
    RelFun (Ordinary.Diagrams.category (shape W) C) (relative W C) where
  obj A := decode A
  map a := decodeMap a
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

theorem identification (W : MorphismProperty J) (C : Relative.{1,0}) :
    RelativeIso (parse W C) where
  injective _ _ h := congrArg (write W C).obj h
  surjective A := ⟨decode A,rfl⟩
  faithful h := congrArg (write W C).map h
  full a := ⟨decodeMap a,rfl⟩
  reflects _ h := h

theorem parse_write (W : MorphismProperty J) (C : Relative.{1,0}) :
    (parse W C).follow (write W C) = RelFun.identity _ := rfl

theorem write_parse (W : MorphismProperty J) (C : Relative.{1,0}) :
    (write W C).follow (parse W C) = RelFun.identity _ := rfl

end
end WeakUnits.Geometry.Localization.Diagrams
