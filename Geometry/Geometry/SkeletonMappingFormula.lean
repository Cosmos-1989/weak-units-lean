module
public import Geometry.EnrichedSkeletonNaturality
public import WeakUnits.StrictRepresentable

@[expose] public section

/-! # Mapping out of the actual restricted representable computes any right extension -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}

variable (x : C.Obj) (c : res i ⋙ G ⟶ T) [G.IsRightKanExtension c]

def atShape : G.obj (op x) ≅ Mapping (res i ⋙ simplicial (yo x).const) T :=
  (Cylinders.eval x G).symm ≪≫ enriched _ c

theorem map_shape {x y : C.Obj} (f : C.hom x y) :
    G.map (opHom f) ≫ (atShape x c).hom =
      (atShape y c).hom ≫ pre ((res i).whiskerLeft (transform (Cylinders.globeArrow f).const)) T := by
  apply (cancel_epi (Cylinders.eval y G).hom).mp
  rw [← Category.assoc, ← Cylinders.natural_eval]
  simp only [atShape,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact restrict_pre c _

theorem eval_post (f : F ⟶ G) :
    post _ f ≫ (Cylinders.eval x G).hom = (Cylinders.eval x F).hom ≫ f.app (op x) := rfl

theorem map_target (i : Theta.Fun D C) (f : T ⟶ U) :
    ((ran i).map f).app (op x) ≫ (atShape x (counit i U)).hom =
      (atShape x (counit i T)).hom ≫ post _ f := by
  apply (cancel_epi (Cylinders.eval x ((ran i).obj T)).hom).mp
  rw [← Category.assoc, ← eval_post]
  simp only [atShape,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact restrict_ran _ _ _

theorem map_unit (i : Theta.Fun D C) (G : Full C) :
    (unit i G).app (op x) ≫ (atShape x (counit i (res i ⋙ G))).hom =
      (Cylinders.eval x G).inv ≫ cut i _ G := by
  apply (cancel_epi (Cylinders.eval x G).hom).mp
  rw [← Category.assoc, ← eval_post]
  simp only [atShape,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact restrict_unit _ _ _

end
end WeakUnits.Geometry.Sites.Skeleton
