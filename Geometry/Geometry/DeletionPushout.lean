module
public import Geometry.CompatibleDeletions

@[expose] public section

/-! # The commuting square of two deletions is a pushout on shapes and on strict nerves -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}
variable {t g w : (theta n).Obj}
    {p : (theta n).hom x y} {q : (theta n).hom x z}
    {r : (theta n).hom y t} {s : (theta n).hom z t}
    {i : (theta n).hom g x} {j : (theta n).hom w x}

theorem nerves (d : Square p q r s) :
    IsPushout ((embedding n).map p) ((embedding n).map q)
      ((embedding n).map r) ((embedding n).map s) := by
  have comm : (embedding n).map p ≫ (embedding n).map r =
      (embedding n).map q ≫ (embedding n).map s := by
    exact ((embedding n).map_comp p r).symm.trans
      ((congrArg (fun f : (theta n).hom x t => (embedding n).map f) d.commutes).trans
        ((embedding n).map_comp q s))
  apply IsPushout.mk' comm
  · intro F f g h _
    have : IsSplitEpi ((embedding n).map r) := split d.residual
    exact (cancel_epi ((embedding n).map r)).mp h
  intro F f g h
  have e := congrArg (evaluateAt x F) h
  rw [evaluate_map,evaluate_map] at e
  obtain ⟨c,u,v⟩ := d.descend _ ((criterion _ _).mp F.property) _ _ e
  refine ⟨(evaluateAt t F).symm c,(evaluateAt y F).injective ?_,
    (evaluateAt z F).injective ?_⟩
  · rw [evaluate_map,Equiv.apply_symm_apply,u]
  rw [evaluate_map,Equiv.apply_symm_apply,v]

theorem deletion_pushout (u : Removes i p) (v : Removes j q)
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (hw : (Support.thetaSystem n).globe w) (hj : (Support.thetaSystem n).inert j)
    (ne : ¬ (g = w ∧ HEq i j)) :
    ∃ (t : (theta n).Obj) (r : (theta n).hom y t) (s : (theta n).hom z t),
      Removes ((theta n).mul j p) r ∧ Removes ((theta n).mul i q) s ∧
      IsPushout (C := Shape (theta n)) (Z := x) (X := y) (Y := z) (P := t) p q r s ∧
      IsPushout ((embedding n).map p) ((embedding n).map q)
        ((embedding n).map r) ((embedding n).map s) := by
  obtain ⟨t,r,s,l,k,e⟩ := diamond u v hg hi hw hj ne
  have h := square u v hw hj l e
  exact ⟨t,r,s,l,k,shapes h,nerves h⟩

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
