module
public import Geometry.IntervalRetraction

@[expose] public section

/-! # The cylinder models the map and retracts by a pointwise weak equivalence -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder
variable {F G H : Full C} (f : F ⟶ G)

def project : obj f ⟶ G :=
  pushout.desc (forget F ≫ f) (𝟙 G) (by rw [← Category.assoc,round,Category.id_comp,Category.comp_id])

theorem section_cap : cap f ≫ project f = 𝟙 G := pushout.inr_desc _ _ _
theorem along : side f ≫ project f = forget F ≫ f := pushout.inl_desc _ _ _

theorem agrees : base f ≫ project f = f := by
  unfold base
  rw [Category.assoc,along,← Category.assoc,round,Category.id_comp]

theorem equivalent : pointwise C (project f) := by
  have c : Cobase.Cube (endpoint F 1) f (side f) (cap f) (𝟙 F) f f (𝟙 G)
      (𝟙 F) (forget F) (𝟙 G) (project f) :=
    ⟨square f,IsPushout.of_id_fst,end_monic F 1,inferInstance,
      by rw [round,Category.id_comp],by rw [Category.id_comp,Category.comp_id],
      (along f).symm,by rw [section_cap,Category.id_comp]⟩
  exact Cobase.objectwise c (trivial F) (projects F) (trivial G)

theorem models (P : Presented C) : P.tested (project f) :=
  P.inverts_pointwise _ (equivalent f)

theorem restriction {T : Full C} (h : Fibrant T) :
    Small.weak (pre (project f) T) ∧
      pre (project f) T ≫ pre (base f) T = pre f T := by
  refine ⟨(Presented.basic_iff _).mpr (equivalent f) T h,?_⟩
  rw [← pre_comp,agrees]

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
