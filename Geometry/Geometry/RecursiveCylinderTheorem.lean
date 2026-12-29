module
public import Geometry.ReplacementLiftSpaces

@[expose] public section

/-! # The cylinder comparison for the recursive realization with its mapping-space tests -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells.Native
variable {n : ℕ} {A B D : Globular.Model n}
namespace Recursive
variable (P : Globular.Display A) (Q : Globular.Display B) (R : Globular.Display D)

open Globular (recursive Replacement)
universe v

theorem objects (A : Globular.Model n) :
    let P := recursive A
    spaces n (obj P) ∧ pointwise (theta n) (leg P) ∧
    (label (weakUnits A)).seq (Positive.arrow (site n) (readMap (leg P))) = P.label ∧
    component (act P P (Globular.Arrow.id A)) = component (𝟙 (obj P)) ∧
    ∀ (T : Pre (theta n)), Outer.CompleteSegal T →
      KanQuillen.LiftTest.{v} (Geometry.arrow (Realization.test
        (weakUnits A) P.replacement.label P.replacement.valid T)) :=
  ⟨target _, weak _, agrees _, one _, fun _ h => lift_labels _ h⟩

theorem arrows (f : Globular.Arrow A B) :
    let P := recursive A
    let Q := recursive B
    KanQuillen.LiftTest.{v} (Geometry.arrow (P.replacement.forget Q.replacement)) ∧
    ContractibleSpace (space (P.lifts Q f)) ∧
    component (leg P ≫ act P Q f) = component (send (marked f) ≫ leg Q) ∧
    (pointwise (theta n) (act P Q f) ↔ f.read.DK) ∧
    (∀ u : (P.lifts Q f).obj 0,
      component (transform (P.evaluate Q (f := f) u)) = component (act P Q f)) ∧
    ∀ {D : Globular.Model n} (g : Globular.Arrow B D),
      component (act P (recursive D) (f.seq g)) =
        component (act P Q f ≫ act Q (recursive D) g) :=
  ⟨lift_arrows _ _,contractible _ _ _,square _ _ _,detects _ _ _,independence _ _ _,
    fun g => mul _ _ _ _ g⟩

theorem four (k : ℕ) :
    Ordinary.LocalizedInverses (Replacement.down 4 k) (Replacement.includeModel 4 k) ∧
    Ordinary.LocalizedInverses (Replacement.evaluate 4 k) (Replacement.recover k) :=
  ⟨Replacement.projection 4 k,Replacement.localization k⟩

end Recursive
end
end WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
