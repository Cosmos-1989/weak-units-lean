module
public import Geometry.LocalizedDensity
public import Geometry.IntrinsicDensity

@[expose] public section

/-! # Absolute right derivation for both rectangular restrictions -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
open Rect
variable (n : ℕ) {H K J : Type*} [Category* H] [Category* K] [Category* J]
    (P : PositiveDiagram (site n) ⥤ H)
    (Q : PositiveDiagram (PureSite.arrows n) ⥤ K)
    (R : PositiveDiagram (axes n) ⥤ J)
    [P.IsLocalization (weak (site n))]
    [Q.IsLocalization (weak (PureSite.arrows n))]
    [R.IsLocalization (weak (axes n))]
theorem positive (Y : PositiveDiagram (site n)) (h : Right.segal Y) :
    DenseTarget (rho n) P R Y :=
  dense_target _ _ _ _ ((lemma_7_2_intrinsic n).1 Y h)

theorem pure_site (Y : PositiveDiagram (PureSite.arrows n)) (h : Right.pureSegal Y) :
    DenseTarget (PureSite.rectangles n) Q R Y :=
  dense_target _ _ _ _ ((lemma_7_2_intrinsic n).2 Y h)

/-- The same rectangular site works on the entire positive category
and on its pure subcategory, in any dimension and any localization. -/
theorem lemma_7_2 :
    (ran (rho n) P R).IsRightDerivedFunctor (comparison (rho n) P R) (weak (axes n)) ∧
    (ran (PureSite.rectangles n) Q R).IsRightDerivedFunctor
      (comparison (PureSite.rectangles n) Q R) (weak (axes n)) ∧
    (∀ Y, Right.segal Y → DenseTarget (rho n) P R Y) ∧
      (∀ Y, Right.pureSegal Y → DenseTarget (PureSite.rectangles n) Q R Y) :=
  ⟨right _ _ _,right _ _ _,positive n P R,pure_site n Q R⟩

end
end WeakUnits.Geometry.Sites.SiteKan
