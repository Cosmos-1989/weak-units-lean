module
public import Geometry.FunctorCategoryLocalization

@[expose] public section

/-! # Localizations of the full mathlib subcategory at the componentwise tests -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

variable (W : MorphismProperty J) (C : Relative.{1,0})

def pack : Models W C ⥤ Base (relative W C) where
  obj A := ⟨A⟩
  map f := f

def unpack : Base (relative W C) ⥤ Models W C where
  obj A := A.val
  map f := f

def change : Models W C ≌ Base (relative W C) where
  functor := pack W C
  inverse := unpack W C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 ((pack W C).obj X))

variable {C}

def post (W : MorphismProperty J) (F : RelFun C D) : Models W C ⥤ Models W D :=
  pack W C ⋙ functor (applyTo W F).toFun ⋙ unpack W D

theorem post_obj (F : RelFun C D) (A : Models W C) :
    ((post W F).obj A).obj = A.obj ⋙ functor F.toFun := rfl

theorem post_map (F : RelFun C D) {A B : Models W C} (f : A ⟶ B) :
    ((post W F).map f).hom = Functor.whiskerRight f.hom (functor F.toFun) := rfl

theorem post_weak (F : RelFun C D) {A B : Models W C} (f : A ⟶ B)
    (h : pointwise W C f) : pointwise W D ((post W F).map f) :=
  fun x => F.weak _ (h x)

variable {M : Type*} [Category* M]

theorem pull_localization (L : Models W C ⥤ M) [L.IsLocalization (pointwise W C)] :
    (unpack W C ⋙ L).IsLocalization (weak (relative W C)) := by
  refine Functor.IsLocalization.of_equivalence_source L (pointwise W C) _
    (weak (relative W C)) (change W C) ?_ ?_ (Iso.refl _)
  · exact fun _ _ _ h => (weak (relative W C)).le_isoClosure _ h
  · exact fun _ _ f h => CategoryTheory.Localization.inverts L (pointwise W C)
      ((unpack W C).map f) h

end
end WeakUnits.Geometry.Localization.Diagrams
