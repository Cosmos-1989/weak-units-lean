module
public import Geometry.DiagramLocalizationCriterion
public import Geometry.CanonicalMarkedNerve

@[expose] public section

/-! # Relative diagrams expressed by Mathlib localizer morphisms -/

namespace WeakUnits.Geometry.DiagramCriterion.Native
open CategoryTheory Categories
open SimplicialHo (Inverses)
noncomputable section
universe v
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]
    {W : MorphismProperty A} {V : MorphismProperty B}
    {J : Type v} [Category.{0} J] {P : MorphismProperty J}
    {F : LocalizerMorphism W V} {G : LocalizerMorphism V W}

/-- Zigzags through functors preserving P, with pointwise W-components. -/
def Linked (u t : LocalizerMorphism P W) : Prop :=
  Relation.EqvGen (fun a b : LocalizerMorphism P W =>
    ∃ η : a.functor ⟶ b.functor, ∀ x, W (η.app x)) u t

/-- A source zigzag for each small relative diagram and a single target zigzag. -/
def DiagramTest (F : LocalizerMorphism W V) (G : LocalizerMorphism V W) : Prop :=
  (∀ {I : Type} [SmallCategory I] {M : MorphismProperty I} (u : LocalizerMorphism M W),
    Linked u (u.comp (F.comp G))) ∧ Linked (.id V) (G.comp F)

open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Joyal.Nerves (data pack unpack)
variable {I : Relative.{v,0}}

def forget (W : MorphismProperty A) : LocalizerMorphism (weak (data W)) W where
  functor := unpack W
  map _ _ _ h := h

def readMap (a : LocalizerMorphism (weak I) W) : RelFun I (data W) where
  obj x := a.functor.obj ⟨x⟩
  map {x y} f := a.functor.map (X := ⟨x⟩) (Y := ⟨y⟩) f
  one x := a.functor.map_id ⟨x⟩
  mul {x y z} f g := a.functor.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g
  weak {x y} f h := @a.map ⟨x⟩ ⟨y⟩ f h

def convert (F : LocalizerMorphism W V) : RelFun (data W) (data V) :=
  readMap ((forget W).comp F)

theorem Linked.along {J : Type*} [Category.{0} J] {P : MorphismProperty J}
    {u t : LocalizerMorphism P W} (h : Linked u t) (a : LocalizerMorphism (weak I) P) :
    Zigzag (readMap (a.comp u)) (readMap (a.comp t)) := by
  induction h with
  | rel x y e =>
    obtain ⟨η,k⟩ := e
    exact .step ⟨fun i => η.app (a.functor.obj ⟨i⟩),fun _ => k _,
      fun {i j} f => η.naturality (a.functor.map (X := ⟨i⟩) (Y := ⟨j⟩) f)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .rev ih
  | trans _ _ _ _ _ l r => exact .join l r

theorem DiagramTest.converted (h : DiagramTest F G) :
    DiagramInverses (convert F) (convert G) := by
  constructor
  · intro I a
    let b := (localizer a).comp (forget W)
    exact (h.1 b).along (.id (weak I))
  exact h.2.along (forget V)

end
end WeakUnits.Geometry.DiagramCriterion.Native
