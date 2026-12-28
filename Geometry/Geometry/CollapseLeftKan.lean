module
public import Geometry.SkeletonRightKan

@[expose] public section

/-! # Pullback along collapse computes the left Kan extension on every lower diagram -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

namespace Collapse
variable (H : Reduction C D) (F : Full D)

abbrev extend := res H.r ⋙ F

def insert : F ⟶ res H.i ⋙ extend H F where
  app x := F.map (opHom (H.counit x.unop))
  naturality x y f := by
    change F.map f ≫ F.map (opHom _) =
      F.map (opHom _) ≫ F.map (opHom (H.r.map (H.i.map f.unop)))
    rw [← F.map_comp,← F.map_comp]
    exact congrArg (fun a => F.map (opHom a)) (H.counit_natural f.unop).symm

def underlying (G : Full C) :
    Transform (read (extend H F)) (read G) ≃ Transform (read F) (read (res H.i ⋙ G)) where
  toFun := H.restrict (F := read F) (X := read G)
  invFun := H.extend (F := read F) (X := read G)
  left_inv := H.extend_restrict (F := read F) (X := read G)
  right_inv := H.restrict_extend (F := read F) (X := read G)

def adjunction (G : Full C) :
    (extend H F ⟶ G) ≃ (F ⟶ res H.i ⋙ G) :=
  (maps _ _).symm.trans ((underlying H F G).trans (maps _ _))

theorem formula {G : Full C} (v : extend H F ⟶ G) :
    adjunction H F G v = insert H F ≫ (res H.i).whiskerLeft v :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

def desc (A : (res H.i).LeftExtension F) :
    Functor.LeftExtension.mk (extend H F) (insert H F) ⟶ A :=
  StructuredArrow.homMk ((adjunction H F A.right).symm A.hom)
    ((formula H F _).symm.trans ((adjunction H F A.right).apply_symm_apply A.hom))

theorem unique (A : (res H.i).LeftExtension F)
    (f : Functor.LeftExtension.mk (extend H F) (insert H F) ⟶ A) :
    f = desc H F A := by
  apply StructuredArrow.hom_ext
  apply (adjunction H F A.right).injective
  rw [formula,formula]
  exact (StructuredArrow.w f).trans (StructuredArrow.w (desc H F A)).symm

theorem isLeftKanExtension : (extend H F).IsLeftKanExtension (insert H F) :=
  ⟨⟨Limits.IsInitial.ofUniqueHom (desc H F) (unique H F)⟩⟩

def pointwise :
    (Functor.LeftExtension.mk (extend H F) (insert H F)).IsPointwiseLeftKanExtension :=
  letI := isLeftKanExtension H F
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

end Collapse

end
end WeakUnits.Geometry.Sites.Skeleton
