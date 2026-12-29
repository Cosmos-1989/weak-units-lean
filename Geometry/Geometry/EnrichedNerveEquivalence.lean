module
public import Geometry.ColumnEvaluation
public import WeakUnits.StrictNerveRecognition

@[expose] public section

/-! # The strict theta nerve equivalence for iterated cartesian enrichment -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

def realization (n : ℕ) : Sites.Shape (theta n) ⥤ StrictCat n :=
  shapes (StrictTower.shapes n)

def Nerve (n : ℕ) : StrictCat n ⥤ Models n := nerve (density n)

theorem nerve_isEquivalence (n : ℕ) : (Nerve n).IsEquivalence := equivalence (density n)

/-- The source uses n iterations of cartesian enrichment of sets.
The target is the Mathlib full subcategory orthogonal to the core inclusions. -/
def strictEquivalence (n : ℕ) : StrictCat n ≌ Models n :=
  letI := nerve_isEquivalence n
  (Nerve n).asEquivalence

def shapesIso (n : ℕ) : Sites.CollapseQuotient.embedding n ≅ realization n ⋙ Nerve n :=
  realizationIso (description n)

def representing (x : Sites.Shape (theta n)) (A : StrictCat n) :
    ((realization n).obj x ⟶ A) ≃ ((Nerve n).obj A).obj.obj (op x) :=
  Equiv.refl _

theorem representing_pre {x y : Sites.Shape (theta n)} {A : StrictCat n}
    (f : x ⟶ y) (u : (realization n).obj y ⟶ A) :
    representing x A ((realization n).map f ≫ u) =
      ((Nerve n).obj A).obj.map f.op (representing y A u) := rfl

theorem representing_post {x : Sites.Shape (theta n)} {A B : StrictCat n}
    (u : (realization n).obj x ⟶ A) (p : A ⟶ B) :
    representing x B (u ≫ p) = ((Nerve n).map p).hom.app _ (representing x A u) := rfl

def string (R : Theta.Shape (theta n)) (A : StrictCat (n+1)) :
    ((realization (n+1)).obj R ⟶ A) ≃ (StrictTower.shapes n).Path A.val R :=
  (value (description (n+1)) R A).trans
    (columnValues (StrictTower.shapes n) A R)

theorem string_map (R : Theta.Shape (theta n)) {A B : StrictCat (n+1)}
    (u : (realization (n+1)).obj R ⟶ A) (p : A ⟶ B) :
    string R B (u ≫ p) = (StrictTower.shapes n).applyPath p (string R A u) := by
  refine (congrArg (columnValues (StrictTower.shapes n) B R)
    (value_post (description (n+1)) (x := R) (T := A) (S := B) u p)).trans ?_
  exact columnValues_map _ p R _

end
end WeakUnits.Geometry.Unital
