module
public import Geometry.SiteKanAdjunction

@[expose] public section

/-! # The derived density comparison as an adjunction unit -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
theorem transpose {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (a : F ⊣ G) {X : A} {Y : B}
    (p : X ⟶ G.obj Y) (q : F.obj X ⟶ Y) (h : F.map p ≫ a.counit.app Y = q) :
    p = a.unit.app X ≫ G.map q := by
  have r : (a.homEquiv X Y).symm p = q := h
  exact ((a.homEquiv X Y).apply_symm_apply p).symm.trans
    (congrArg (a.homEquiv X Y) r)

abbrev mapToRan (L : Index V W) (X : PositiveDiagram W) :
    X ⟶ (computed L).obj ((Right.restrictDiagram L).obj X) :=
  (Right.totalUnit L).app X

/-- The comparison already used for rectangular density is exactly
the transpose of the resolution of the restricted diagram. -/
theorem transpose_unit (X : PositiveDiagram W) :
    mapToRan L X = (strict L).unit.app X ≫
      (Right.standard L).map ((Inert.unit V).app ((Right.restrictDiagram L).obj X)) := by
  apply transpose (strict L)
  have e : (strict L).counit = (index L).op.ranCounit (H := SSet.{0}) :=
    Functor.ranAdjunction_counit _ _
  rw [e]
  exact Right.total_fac L X

end
end WeakUnits.Geometry.Sites.SiteKan
