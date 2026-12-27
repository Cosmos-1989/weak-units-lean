module
public import Geometry.KanMonomorphisms
public import Geometry.DiscreteRealization
public import WeakUnits.PositiveColimit

@[expose] public section

/-! # The bar augmentation to Mathlib's left Kan extension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

namespace Extension
variable (R : Forms W) (F : PositiveDiagram W)

abbrev derived (F : PositiveDiagram W) :=
  simplicial (Forms.bar (readPositive F))

def augmentation : derived F ⟶ (standard W).obj F :=
  transform (R.project (readPositive F)) ≫ (canonical R F).hom

theorem augmentation_natural {F G : PositiveDiagram W} (a : F ⟶ G) :
    transform (Forms.barMap (readPositiveMap a)) ≫ augmentation R G =
      augmentation R F ≫ (standard W).map a := by
  unfold augmentation
  erw [Category.assoc _ (canonical R F).hom,canonical_naturality,← Category.assoc,← Category.assoc]
  exact congrArg (fun b => transform b ≫ (canonical R G).hom)
    (R.project_natural (readPositiveMap a))

def component (i : (Shape C)ᵒᵖ) :=
  (SSet.toTop.map ((augmentation R F).app i)).hom

/-- The comparison goes all the way from the diagonal of the
last-vertex replacement to the chosen left Kan extension. -/
def splitting (i : (Shape C)ᵒᵖ) : Fibrewise.Splitting (component R F i) := by
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso ((canonical R F).app i))
  apply (Fibrewise.realize_split (R.retractBar (readPositive F) i.unop)).post e
  intro x
  unfold component augmentation
  exact ConcreteCategory.congr_hom
    (SSet.toTop.map_comp ((transform (R.project (readPositive F))).app i)
      ((canonical R F).hom.app i)).symm x

theorem compare (i : (Shape C)ᵒᵖ) : Fibrewise.Universal (component R F i) :=
  (splitting R F i).universal

end Extension

end Sites

end
end WeakUnits.Geometry
