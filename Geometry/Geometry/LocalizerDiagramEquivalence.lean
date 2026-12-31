module
public import Geometry.LocalizerComparisonCriterion
public import Geometry.RelativeFunctorCategory

@[expose] public section

/-! # The small diagram test is unchanged on passage to Mathlib categories -/

namespace WeakUnits.Geometry.DiagramCriterion.Native
open CategoryTheory Categories
open WeakUnits.Geometry.Localization.Diagrams (shape encode)
open Ordinary (Relative RelFun Zigzag DiagramInverses)
noncomputable section
universe u v
variable {C D : Relative.{1,0}} {I : Relative.{v,0}}
    {J : Type u} [Category.{0} J] {P : MorphismProperty J}
    {A : Type 1} [Category.{0} A] {W : MorphismProperty A}

/-- Precompose each vertex of a zigzag with one morphism of localizers. -/
theorem Linked.pre {x y : LocalizerMorphism P W} (h : Linked x y)
    {K : Type*} [Category.{0} K] {V : MorphismProperty K} (a : LocalizerMorphism V P) :
    Linked (a.comp x) (a.comp y) := by
  induction h with
  | rel x y e =>
    obtain ⟨η,k⟩ := e
    exact .rel _ _ ⟨Functor.whiskerLeft a.functor η,fun i => k _⟩
  | refl => exact .refl _
  | symm _ _ _ k => exact .symm _ _ k
  | trans _ _ _ _ _ k l => exact .trans _ _ _ k l

theorem via_mathlib {x y : RelFun I C} (h : Zigzag x y) : Linked (localizer x) (localizer y) := by
  induction h with
  | step e =>
    exact .rel _ _ ⟨⟨fun i => e.val i.val,fun _ _ f => e.natural f⟩,fun i => e.weak i.val⟩
  | refl => exact .refl _
  | rev _ k => exact .symm _ _ k
  | join _ _ k l => exact .trans _ _ _ k l

def fromMap (a : LocalizerMorphism (weak I) (weak C)) : RelFun I C where
  obj i := (a.functor.obj ⟨i⟩).val
  map {x y} f := a.functor.map (X := ⟨x⟩) (Y := ⟨y⟩) f
  one x := a.functor.map_id ⟨x⟩
  mul {x y z} f g := a.functor.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g
  weak {x y} f h := @a.map ⟨x⟩ ⟨y⟩ f h

theorem from_mathlib {x y : LocalizerMorphism (weak I) (weak C)}
    (h : Linked x y) : Zigzag (fromMap x) (fromMap y) := by
  induction h with
  | rel x y e =>
    obtain ⟨η,k⟩ := e
    exact .step ⟨fun i => η.app ⟨i⟩,fun i => k ⟨i⟩,
      fun {i j} f => η.naturality (X := ⟨i⟩) (Y := ⟨j⟩) f⟩
  | refl => exact .refl _
  | symm _ _ _ k => exact .rev k
  | trans _ _ _ _ _ k l => exact .join k l

def intoIndex {K : Type} [SmallCategory K] (M : MorphismProperty K) :
    LocalizerMorphism M (weak (shape M)) where
  functor := { obj x := ⟨x⟩, map f := f }
  map _ _ _ h := h

theorem diagram_iff {F : RelFun C D} {G : RelFun D C} :
    DiagramInverses F G ↔ DiagramTest (localizer F) (localizer G) := by
  constructor
  · intro h
    refine ⟨?_,via_mathlib h.2⟩
    intro K _ M u
    let t := encode (W := M) (C := C) ⟨u.functor,u.map⟩
    exact (via_mathlib (h.1 _ t)).pre (intoIndex M)
  intro h
  exact ⟨fun K a => from_mathlib (h.1 (localizer a)),from_mathlib h.2⟩

end
end WeakUnits.Geometry.DiagramCriterion.Native
