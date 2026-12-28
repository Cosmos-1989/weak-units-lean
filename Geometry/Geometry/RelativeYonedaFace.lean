module
public import Geometry.EnrichedCollapse
public import WeakUnits.GlobeBoundaryAttachment

@[expose] public section

/-! # Evaluation at a lower face under the enriched extension formula -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

variable {w : D.Obj} {z : C.Obj} (f : C.hom (i.obj w) z)

def relative (f : C.hom (i.obj w) z) : NatMap (yo w) ((yo z).pull i) :=
  Theta.Site.yoneda _ f

theorem cut_eval (G : Full C) :
    cut i (simplicial (yo z).const) G ≫ pre (transform (relative (i := i) f).const)
      (res i ⋙ G) ≫ (Cylinders.eval w (res i ⋙ G)).hom =
      (Cylinders.eval z G).hom ≫ G.map (opHom f) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro r
  change ((r : Transform ((yo z).const.tensor (Pasting.simplex m.unop.len)) (read G)).val
    (i.obj w)).app (C.mul (i.map (D.unit w)) f,Pasting.Arrow.ident _) =
      ((read G).act f).app ((r.val z).app (C.unit z,Pasting.Arrow.ident _))
  rw [i.ident,C.left]
  conv_lhs => rw [← C.right f]
  exact r.natural f (C.unit z,Pasting.Arrow.ident _)

theorem eval_at_face (c : res i ⋙ G ⟶ T) [G.IsRightKanExtension c] :
    (atShape z c).hom ≫ pre (transform (relative (i := i) f).const) T ≫
      (Cylinders.eval w T).hom = G.map (opHom f) ≫ c.app (op w) := by
  apply (cancel_epi (Cylinders.eval z G).hom).mp
  simp only [atShape,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact congrArg (fun u => u ≫ c.app (op w)) (cut_eval (i := i) (w := w) f G)

end
end WeakUnits.Geometry.Sites.Skeleton
