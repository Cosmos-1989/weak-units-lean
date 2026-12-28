module
public import Geometry.SpanComparisons
public import WeakUnits.StrictDiagramRefinement

@[expose] public section

/-! # Objectwise weak equivalences in the functor category -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Cells Cells.Native
open Categories (Base weak)
open Ordinary (Relative RelFun SingleRefinement DiagramInverses)
variable {C D : Relative.{1,0}}

/-- Small ordinary diagrams can be read with no prescribed weak arrows on the index. -/
def plain (J : Type) [Category.{0} J] : Relative.{0,0} where
  toCategory := Categories.read J
  weak _ := False

def extract (A : J ⥤ Base C) : RelFun (plain J) C where
  toFun := sourceData A
  weak _ h := h.elim

def showDiagram (M : RelFun (plain J) C) : J ⥤ Base C :=
  sourceFunctor (C := C) M.toFun

/-- This relation allows intermediate diagrams with arbitrary values in the same model. -/
def Linked (A B : J ⥤ Base C) : Prop := Relation.EqvGen WeakLeg A B

theorem from_changes {M N : RelFun (plain J) C} (h : Ordinary.Zigzag M N) :
    Linked (showDiagram M) (showDiagram N) := by
  induction h with
  | step c => exact .rel _ _ ⟨⟨c.val,fun _ _ f => c.natural f⟩,c.weak⟩
  | refl => exact .refl _
  | rev _ t => exact .symm _ _ t
  | join _ _ t u => exact .trans _ _ _ t u

theorem to_changes {A B : J ⥤ Base C} (h : Linked A B) :
    Ordinary.Zigzag (extract A) (extract B) := by
  induction h with
  | rel _ _ c =>
    obtain ⟨t,k⟩ := c
    exact .step ⟨fun x => t.app x,k,fun f => t.naturality f⟩
  | refl => exact .refl _
  | symm _ _ _ t => exact .rev t
  | trans _ _ _ _ _ a b => exact .join a b

theorem linked_iff {A B : J ⥤ Base C} :
    Linked A B ↔ Ordinary.Zigzag (extract A) (extract B) :=
  ⟨to_changes,fun z => from_changes z⟩

theorem Linked.post {A B : J ⥤ Base C} (h : Linked A B) (F : RelFun C D) :
    Linked (A ⋙ Categories.functor F.toFun) (B ⋙ Categories.functor F.toFun) :=
  from_changes ((to_changes h).post F)

end
end WeakUnits.Geometry.Sites.Diagrams
