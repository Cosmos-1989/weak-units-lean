module
public import Geometry.MarkedEndInclusion
public import Geometry.InvariantPushouts

@[expose] public section

/-! # The simultaneous cylinder attachment as a pushout with a monic leg -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

variable {F : Full C}

theorem square : IsPushout (insert A) (evaluate A) (transform (segment A)) (legs A) := by
  apply IsPushout.mk' (comm A)
  · intro F u v e k
    have p := congrArg (fun t => coprod.inl ≫ t) k
    have q := congrArg (fun t => coprod.inr ≫ t) k
    unfold legs at p q
    rw [coprod.inl_desc_assoc,coprod.inl_desc_assoc] at p
    rw [coprod.inr_desc_assoc,coprod.inr_desc_assoc] at q
    exact read_injective (determines A (u := readMap u) (v := readMap v)
      (congrArg readMap e) (congrArg readMap p) (congrArg readMap q))
  intro F u v e
  let l := glue A (readMap u) (readMap (coprod.inl ≫ v)) (readMap (coprod.inr ≫ v))
    (read_start A e) (read_finish A e)
  refine ⟨maps (simplicial A.attach) F l,read_injective ?_,coprod.hom_ext ?_ ?_⟩
  · exact Transform.ext fun _ _ _ => rfl
  · unfold legs
    rw [coprod.inl_desc_assoc]
    exact read_injective (Transform.ext fun _ _ _ => rfl)
  unfold legs
  rw [coprod.inr_desc_assoc]
  exact read_injective (Transform.ext fun _ _ _ => rfl)

theorem realized : Shapes (insert A) (evaluate A) (transform (segment A)) (legs A) :=
  shapes (square A)

theorem mapping (k : Fibrant F) :
    FibrantSquare (pre (transform (segment A)) F) (pre (legs A) F)
      (pre (insert A) F) (pre (evaluate A) F) :=
  fibrant_square (square A) (insert_mono A) k

def comparison : pushout (insert A) (evaluate A) ≅ simplicial A.attach :=
  (square A).isoPushout.symm

theorem from_tube : pushout.inl _ _ ≫ (comparison A).hom = transform (segment A) :=
  (square A).inl_isoPushout_inv

theorem from_vertices : pushout.inr _ _ ≫ (comparison A).hom = legs A :=
  (square A).inr_isoPushout_inv

end Cylinders
end
end WeakUnits.Geometry.Sites
