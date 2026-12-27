module
public import Geometry.PositiveIndices
public import Geometry.KanMonomorphisms

@[expose] public section

/-! # The enriched formula is a pointwise Mathlib right Kan extension -/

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

def candidate := positive (Strict.obj L Y)

def evaluation : (index L).op ⋙ candidate L Y ⟶ positive Y :=
  positiveMap (Strict.counit L Y)

def underlying (G : PositiveDiagram W) :
    Mor (readPositive G) (Strict.obj L Y) ≃ Mor (readPositive ((index L).op ⋙ G)) Y where
  toFun := Strict.restrictTo (F := L) (P := readPositive G) (Y := Y)
  invFun := Strict.lift (F := L) (P := readPositive G) (Y := Y)
  left_inv := Strict.left (F := L) (P := readPositive G) (Y := Y)
  right_inv := Strict.right (F := L) (P := readPositive G) (Y := Y)

def homEquiv (G : PositiveDiagram W) :
    (G ⟶ candidate L Y) ≃ ((index L).op ⋙ G ⟶ positive Y) :=
  (positiveSource _ _).symm.trans ((underlying L Y G).trans (positiveSource _ _))

theorem restriction {G : PositiveDiagram W} (v : G ⟶ candidate L Y) :
    homEquiv L Y G v = Functor.whiskerLeft (index L).op v ≫ evaluation L Y :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

def lift (A : (index L).op.RightExtension (positive Y)) :
    A ⟶ Functor.RightExtension.mk (candidate L Y) (evaluation L Y) :=
  CostructuredArrow.homMk ((homEquiv L Y A.left).symm A.hom)
    ((restriction L Y _).symm.trans ((homEquiv L Y A.left).apply_symm_apply A.hom))

theorem unique (A : (index L).op.RightExtension (positive Y))
    (f : A ⟶ Functor.RightExtension.mk (candidate L Y) (evaluation L Y)) :
    f = lift L Y A := by
  apply CostructuredArrow.hom_ext
  apply (homEquiv L Y A.left).injective
  rw [restriction,restriction]
  exact (CostructuredArrow.w f).trans (CostructuredArrow.w (lift L Y A)).symm

theorem isRightKanExtension : (candidate L Y).IsRightKanExtension (evaluation L Y) :=
  ⟨⟨Limits.IsTerminal.ofUniqueHom (lift L Y) (unique L Y)⟩⟩

def pointwise :
    (Functor.RightExtension.mk (candidate L Y) (evaluation L Y)).IsPointwiseRightKanExtension :=
  letI := isRightKanExtension L Y
  Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _ _

abbrev standard (L : Index V W) : PositiveDiagram V ⥤ PositiveDiagram W :=
  Functor.ran (H := SSet.{0}) (index L).op

abbrev counit (Y : Positive.Space V) :
    (index L).op ⋙ (standard L).obj (positive Y) ⟶ positive Y :=
  ((index L).op.ranCounit (H := SSet.{0})).app (positive Y)

def canonical : candidate L Y ≅ (standard L).obj (positive Y) :=
  letI := isRightKanExtension L Y
  Functor.rightKanExtensionUnique _ (evaluation L Y) _ (counit L Y)

theorem canonical_fac :
    (index L).op.whiskerLeft (canonical L Y).hom ≫ counit L Y = evaluation L Y := by
  have := isRightKanExtension L Y
  unfold canonical
  rw [Functor.rightKanExtensionUnique_hom,Functor.liftOfIsRightKanExtension_fac]

end Right

end Sites

end
end WeakUnits.Geometry
