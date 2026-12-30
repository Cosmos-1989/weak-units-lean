module
public import Geometry.MarkedCategoryProduct

@[expose] public section

/-! # A quasicategorical localization unit for a Mathlib morphism property -/
namespace WeakUnits.Geometry.Joyal.Nerves
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open Joyal.Marked
open SimplicialHo (Related diagrams)
noncomputable section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
    {A B T : SSet.{1}} {i : nerve C ⟶ A} {j : nerve D ⟶ B}
open Categories (Base weak)
open WeakUnits.Geometry.Localization (quasi quasiUnit original extension_test)
def data (W : MorphismProperty C) : Ordinary.Relative.{1,0} where
  toCategory := Categories.read C
  weak := fun {_ _} f => W f

def pack (W : MorphismProperty C) : C ⥤ Base (data W) where
  obj x := ⟨x⟩
  map f := f

def unpack (W : MorphismProperty C) : Base (data W) ⥤ C where
  obj x := x.val
  map f := f

def bundle (W : MorphismProperty C) : nerve C ≅ original (data W) where
  hom := nerveMap (pack W)
  inv := nerveMap (unpack W)
  hom_inv_id := rfl
  inv_hom_id := rfl

instance (W : MorphismProperty C) [W.IsMultiplicative] :
    (weak (data W)).IsMultiplicative where
  id_mem x := W.id_mem x.val
  comp_mem f g a b := W.comp_mem f g a b

abbrev localized (W : MorphismProperty C) [W.IsMultiplicative] := quasi (data W)

def unit (W : MorphismProperty C) [W.IsMultiplicative] : nerve C ⟶ localized W :=
  (bundle W).hom ≫ quasiUnit _

theorem test (W : MorphismProperty C) [W.IsMultiplicative] :
    ExtensionTest (mark W) (unit W) := (extension_test (data W)).preIso (bundle W)

theorem localization (W : MorphismProperty C) [W.IsMultiplicative] :
    IsLocalization (mark W) (unit W) := (test W).localization

theorem product (W : MorphismProperty C) (V : MorphismProperty D)
    [W.IsMultiplicative] [V.IsMultiplicative] :
    ExtensionTest (boxes (mark W) (mark V)) (unit W ⊗ₘ unit V) :=
  (test W).product (test V) (reflexive W) (reflexive V)

end
end WeakUnits.Geometry.Joyal.Nerves
