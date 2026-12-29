module
public import Geometry.DiagonalRightFunctor
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

@[expose] public section

/-! # The enriched extension realizes the ordinary adjunction and pointwise right Kan extension -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
variable {C D : Theta.Cat} {V : Wide D} {W : Wide C}
  (I : Index V W) {X Y : Full C} {U Z : Full D}

def transposition (X : Full C) (U : Full D) :
    ((pull I.toFun).obj X ⟶ U) ≃ (X ⟶ (push I).obj U) where
  toFun := lift I
  invFun g := (pull I.toFun).map g ≫ (counit I).app U
  left_inv := triangle I
  right_inv _ := unique I (triangle I _)

def core : Adjunction.CoreHomEquiv (pull I.toFun) (push I) where
  homEquiv := transposition I
  homEquiv_naturality_left_symm f g := by
    change (pull I.toFun).map (f ≫ g) ≫ _ = _
    rw [Functor.map_comp,Category.assoc]
    rfl
  homEquiv_naturality_right {X Y Z} f g := by
    apply unique I
    change (pull I.toFun).map (lift I _) ≫ _ =
      (pull I.toFun).map (lift I _ ≫ _) ≫ _
    rw [triangle,Functor.map_comp,Category.assoc]
    have s : (pull I.toFun).map ((push I).map g) ≫ (counit I).app Z =
        (counit I).app Y ≫ g := (counit I).naturality g
    rw [s,← Category.assoc,triangle]

def adjunction : pull I.toFun ⊣ push I := Adjunction.mkOfHomEquiv (core I)

theorem transpose (f : (pull I.toFun).obj X ⟶ U) :
    (adjunction I).homEquiv X U f = lift I f := by
  rw [adjunction,Adjunction.mkOfHomEquiv_homEquiv]
  rfl

def arrow (U : Full D) (t : (functor I.toFun).op.RightExtension U) :
    t ⟶ Functor.RightExtension.mk ((push I).obj U) ((counit I).app U) :=
  CostructuredArrow.homMk (lift I t.hom) (triangle I _)

theorem extension (U : Full D) :
    ((push I).obj U).IsRightKanExtension ((counit I).app U) := by
  refine ⟨⟨Limits.IsTerminal.ofUniqueHom (arrow I U) ?_⟩⟩
  intro t m
  apply CostructuredArrow.hom_ext
  exact unique I ((CostructuredArrow.w m).trans (CostructuredArrow.w (arrow I U t)).symm)

def pointwiseExtension (U : Full D) :
    (Functor.RightExtension.mk ((push I).obj U) ((counit I).app U)).IsPointwiseRightKanExtension :=
  letI := extension I U
  Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _ _

end
end WeakUnits.Geometry.Sites.Rectangular
