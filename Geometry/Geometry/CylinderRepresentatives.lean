module
public import Geometry.CylinderAsFunctor

@[expose] public section

/-! # Representatives by the marked cylinder construction and its unit -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Cells.Native
open Ordinary (RelFun DiagramInverses Zigzag)
open ObjectProperty (homMk)
namespace MarkedCompletion.GlobularCylinder
variable {n : ℕ}

open scoped WeakUnits.Geometry.Strings
open WeakUnits.Geometry.Localization (Comparison compared)

theorem theorem_1_1 (A : Full (theta 4)) (c : Complete A) (t : Truncated A) :
    ∃ X : Globular.Model 4, ∃ f : completed (weakUnits X) ⟶ A,
      pointwise _ f ∧ ∃ g : A ⟶ completed (weakUnits X), pointwise _ g ∧ Inverse f g := by
  obtain ⟨X,f,w,_⟩ := Sites.theorem_1_1 A c t
  let h := (iso (weakUnits X)).hom ≫ f
  have k : pointwise _ h := fun y => (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp (iso_pointwise (weakUnits X) y))
      ((Small.weak_iff _).mp (w y)))
  exact ⟨X,h,k,inverse (fixed _) c.1 h k⟩

/-- A natural transformation with monic components, defined before
choosing any model of the localization. -/
def positiveUnit (n : ℕ) : nerve n ⋙ kan n ⟶ nerve n ⋙ realization n :=
  Functor.whiskerLeft (nerve n) (insert n)

theorem positiveUnit_mono (n : ℕ) : CategoryTheory.Mono (positiveUnit n) :=
  (NatTrans.mono_iff_mono_app _).mpr fun X => mono (weakUnits X.val)

theorem theorem_1_2 : Comparison (forward 4) Sites.choose :=
  compared (Geometry.Strings.both (diagrams.localize_both Globular.source_laws
    (laws _) (Globular.identities _) (identities _)))

end MarkedCompletion.GlobularCylinder
end
end WeakUnits.Geometry.Sites
