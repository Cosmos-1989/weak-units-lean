module
public import Geometry.DerivedDensityUnit

@[expose] public section

/-! # Restriction on all localized arrows into a dense target -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
    {H K : Type*} [Category* H] [Category* K]
    (P : PositiveDiagram W ⥤ H) (Q : PositiveDiagram V ⥤ K)
    [P.IsLocalization (weak W)] [Q.IsLocalization (weak V)]
theorem bijective_of_unit {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (a : F ⊣ G) (X Y : A) (h : IsIso (a.unit.app Y)) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  let e : (X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y) :=
    (asIso (a.unit.app Y)).homToEquiv.trans (a.homEquiv X (F.obj Y)).symm
  have eq : F.map = (e : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
    funext f
    apply (a.homEquiv _ _).injective
    change a.homEquiv X _ (F.map f) = a.homEquiv X _
      ((a.homEquiv X _).symm (f ≫ a.unit.app Y))
    rw [Equiv.apply_symm_apply]
    exact (a.unit.naturality f).symm
  rw [eq]
  exact e.bijective

/-- The source is arbitrary, including objects of the localized
category that are not given by a specified Segal diagram. -/
def DenseTarget (Y : PositiveDiagram W) : Prop :=
  IsIso ((adj L P Q).unit.app (P.obj Y)) ∧
  ∀ X : H, Function.Bijective ((restrict L P Q).map :
    (X ⟶ P.obj Y) → ((restrict L P Q).obj X ⟶ (restrict L P Q).obj (P.obj Y)))

theorem dense_target (Y : PositiveDiagram W) (h : Right.Computation L Y) :
    DenseTarget L P Q Y :=
  ⟨dense_is_iso L P Q Y h,fun X =>
    bijective_of_unit (adj L P Q) X _ (dense_is_iso L P Q Y h)⟩

end
end WeakUnits.Geometry.Sites.SiteKan
