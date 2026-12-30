module
public import Geometry.AssembledHomMultiplication
public import WeakUnits.EnrichmentRecognition

@[expose] public section

/-! # Reconstruction of a weakly unital category from its strict enrichment -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Enrichment
noncomputable section
variable {n : ℕ} (C : Nonunital n)
/-- A condition on the input arrows alone, quantified over all objects. -/
def hasWeakUnits := Unital (operation C)

theorem admissibility : (tower (operation C)).Recursive ↔ hasWeakUnits C :=
  recursive_iff (operation C)

variable (u : hasWeakUnits C)

def rebuild : Source (n+1) := ⟨model (operation C) u⟩

theorem rebuilt : recursiveHoms (rebuild C u) = recovered C ((admissibility C).mpr u) := rfl

def identifyHom (x y : C.O) : (recursiveHoms (rebuild C u)).hom x y ≅ C.hom x y :=
  homIso C x y

theorem rebuild_mul (x y z : C.O) :
    (recursiveHoms (rebuild C u)).mul x y z ≫ (identifyHom C u x z).hom =
      Globular.Products.onArrows (identifyHom C u x y).hom (identifyHom C u y z).hom ≫
        C.mul x y z :=
  multiplication_square C ((admissibility C).mpr u) x y z

theorem realization_of_enrichment (h : hasWeakUnits C) :
    ∃ (X : Source (n+1)) (e : C.O ≃ (recursiveHoms X).O)
      (i : ∀ x y, (recursiveHoms X).hom (e x) (e y) ≅ C.hom x y),
      ∀ x y z, (recursiveHoms X).mul (e x) (e y) (e z) ≫ (i x z).hom =
        Globular.Products.onArrows (i x y).hom (i y z).hom ≫ C.mul x y z :=
  ⟨rebuild C h, Equiv.refl _,identifyHom C h,rebuild_mul C h⟩

end
end WeakUnits.Geometry.GlobularHoms
