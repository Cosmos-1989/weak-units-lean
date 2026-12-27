module
public import Geometry.PositiveRan
public import Geometry.WeakKanExtension
public import Geometry.GeometricPasting

@[expose] public section

/-! # The canonical derived unit computed with Mathlib's chosen right Kan extension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

variable {D : Theta.Cat} {V : Wide D}

namespace Right
open Ran
variable (L : Index V W) (Y : Positive.Space V)

variable (F : PositiveDiagram W)

abbrev value : PositiveDiagram W :=
  (standard L).obj (positive (replace ((readPositive F).pull L)))

def insert : (index L).op ⋙ F ⟶ positive (replace ((readPositive F).pull L)) :=
  positiveSource _ _ (eta ((readPositive F).pull L))

def derived : F ⟶ value L F :=
  Functor.liftOfIsRightKanExtension _ (counit L (replace ((readPositive F).pull L))) _
    (insert L F)

theorem derived_fac : (index L).op.whiskerLeft (derived L F) ≫
    counit L (replace ((readPositive F).pull L)) = insert L F :=
  Functor.liftOfIsRightKanExtension_fac _ _ _ _

def explicit : F ⟶ candidate L (replace ((readPositive F).pull L)) :=
  positiveSource _ _ (derivedUnit L (readPositive F))

theorem explicit_fac : (index L).op.whiskerLeft (explicit L F) ≫
    evaluation L (replace ((readPositive F).pull L)) = insert L F := by
  refine Eq.trans ?_ (congrArg (fun a => positiveSource ((index L).op ⋙ F)
    (replace ((readPositive F).pull L)) a) (derivedUnit_counit L (readPositive F)))
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem formula : derived L F =
    explicit L F ≫ (canonical L (replace ((readPositive F).pull L))).hom := by
  apply Functor.hom_ext_of_isRightKanExtension _ (counit L (replace ((readPositive F).pull L)))
  erw [Functor.whiskerLeft_comp,Category.assoc,canonical_fac,explicit_fac,derived_fac]

theorem density (k : ∀ x, Pasting.KanObject ((readPositive F).obj x))
    (s : (unit L (readPositive F)).Weak) : Extension.objectwise (derived L F) := by
  rw [formula]
  intro i K h
  erw [NatTrans.comp_app,extract_comp]
  have w := ((derivedUnit_iff (F := L) (P := readPositive F) (fun x => k (L.obj x))).mpr s) i.unop
  exact Pasting.KanTest.comp
    (Pasting.KanTest.of_equiv (f := extract ((explicit L F).app i)) w)
    (Extension.iso_test ((canonical L (replace ((readPositive F).pull L))).app i)) h

theorem mapping (k : ∀ x, Pasting.KanObject ((readPositive F).obj x))
    (s : (unit L (readPositive F)).Weak) (P : Positive.Space W) :
    RealizedEquivalence (res L P (readPositive F)) :=
  of_hequiv (res_equiv L P s k)

end Right

end Sites

end
end WeakUnits.Geometry
