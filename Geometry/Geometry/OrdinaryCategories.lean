module
public import WeakUnits.Ordinary
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

@[expose] public section

/-! # Bundling the project's relative categories and functors in Mathlib -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z

/-- Keep the category as an index. In particular the original category
and its formal localization can have the same type of objects. -/
structure Object (C : Ordinary.Category.{u,v}) where
  val : C.Obj

instance (C : Ordinary.Category.{u,v}) : Category.{v} (Object C) where
  Hom X Y := C.Hom X.val Y.val
  id X := C.one X.val
  comp := C.mul
  id_comp := C.left
  comp_id := C.right
  assoc := C.assoc

def read (E : Type w) [Category.{z} E] : Ordinary.Category.{w,z} where
  Obj := E
  Hom X Y := X ⟶ Y
  one X := 𝟙 X
  mul f g := f ≫ g
  left := Category.id_comp
  right := Category.comp_id
  assoc := Category.assoc

section
variable {C : Ordinary.Category.{u,v}} {D : Ordinary.Category.{w,z}}

def functor (F : Ordinary.Fun C D) : Object C ⥤ Object D where
  obj a := ⟨F.obj a.val⟩
  map f := F.map f
  map_id a := F.one a.val
  map_comp f g := F.mul f g

def iso {x y : C.Obj} (e : Ordinary.Iso C x y) : (⟨x⟩ : Object C) ≅ ⟨y⟩ where
  hom := e.to
  inv := e.inv
  hom_inv_id := e.unit
  inv_hom_id := e.counit

theorem equivalence {F : Ordinary.Fun C D} (e : Ordinary.Equivalence F) :
    (functor F).IsEquivalence where
  faithful := ⟨fun {x y} => (e.1 x.val y.val).1⟩
  full := ⟨fun {x y} => (e.1 x.val y.val).2⟩
  essSurj := ⟨fun y => by
    obtain ⟨x,⟨h⟩⟩ := e.2 y.val
    exact ⟨⟨x⟩,⟨(iso h).symm⟩⟩⟩

def readFunctor {E : Type w} [Category.{z} E] (F : Object C ⥤ E) :
    Ordinary.Fun C (read E) where
  obj x := F.obj ⟨x⟩
  map {x y} f := F.map (X := ⟨x⟩) (Y := ⟨y⟩) f
  one x := F.map_id ⟨x⟩
  mul {x y z} f g := F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g

def toTarget {E : Type w} [Category.{z} E] (F : Ordinary.Fun C (read E)) :
    Object C ⥤ E where
  obj x := F.obj x.val
  map f := F.map f
  map_id x := F.one x.val
  map_comp f g := F.mul f g
end

abbrev Base (C : Ordinary.Relative.{u,v}) := Object C.toCategory
abbrev Words (C : Ordinary.Relative.{u,v}) := Object C.loc

def weak (C : Ordinary.Relative.{u,v}) : MorphismProperty (Base C) :=
  fun _ _ f => C.weak f

def includeWords (C : Ordinary.Relative.{u,v}) : Base C ⥤ Words C := functor C.embed

def localizer {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}}
    (F : Ordinary.RelFun C D) : LocalizerMorphism (weak C) (weak D) where
  functor := functor F.toFun
  map _ _ f h := F.weak f h

end
end WeakUnits.Geometry.Categories
