module
public import Geometry.CollapseRelations

@[expose] public section

/-! # The collapse as a multicoequalizer in the category of strict Segal presheaves -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}

open Theta.GlobularTest (UniversalQuotient)

def evaluateAt (x : (theta n).Obj) (F : Models n) :
    ((embedding n).obj x ⟶ F) ≃ (data F.obj).obj x where
  toFun f := yonedaEquiv f.hom
  invFun a := ⟨yonedaEquiv.symm a⟩
  left_inv f := by ext1; exact yonedaEquiv.symm_apply_apply f.hom
  right_inv a := yonedaEquiv.apply_symm_apply a

theorem evaluate_map {F : Models n} (p : (theta n).hom x y) (f : (embedding n).obj y ⟶ F) :
    evaluateAt x F ((embedding n).map p ≫ f) = (data F.obj).res p (evaluateAt y F f) :=
  (yonedaEquiv_naturality f.hom (show (show Shape (theta n) from x) ⟶ y from p)).symm

variable {X : SetPre (theta n)} (a : X.obj x) {p : (theta n).hom x y}
    (u : UniversalQuotient (Support.thetaSystem n) X p a) (hp : Split p)

theorem fork_equations (E : Multicofork (equations a)) :
    Equations a (data E.pt.obj) (evaluateAt x E.pt (E.π ())) := by
  intro r
  exact (evaluate_map r.i (E.π ())).symm.trans
    ((congrArg (evaluateAt r.g E.pt) (E.condition r)).trans
      (evaluate_map (identityOn a r) (E.π ())))

include u in
theorem quotient_factor (E : Multicofork (equations a)) :
    ∃ m : (embedding n).obj y ⟶ E.pt, (embedding n).map p ≫ m = E.π () ∧
      ∀ l, (embedding n).map p ≫ l = E.π () → l = m := by
  have k := GlobularTest.strict_iff.mpr ((criterion _ _).mp E.pt.property)
  obtain ⟨b,e,h⟩ := (u _ k _).mp ((equations_iff _ _).mp (fork_equations a E))
  refine ⟨(evaluateAt y E.pt).symm b,?_,?_⟩
  · apply (evaluateAt x E.pt).injective
    rw [evaluate_map,Equiv.apply_symm_apply,e]
  intro l r
  apply (evaluateAt y E.pt).injective
  rw [Equiv.apply_symm_apply]
  exact h _ ((evaluate_map p l).symm.trans (congrArg (evaluateAt x E.pt) r))

def colimit : IsColimit (quotient a u hp) :=
  Multicofork.IsColimit.mk _
    (fun E => (quotient_factor a u E).choose)
    (fun E _ => (quotient_factor a u E).choose_spec.1)
    (fun E m k => (quotient_factor a u E).choose_spec.2 m (k ()))

theorem split (hp : Split p) : IsSplitEpi ((embedding n).map p) := by
  obtain ⟨s,e⟩ := hp
  exact ⟨⟨(embedding n).map s,((embedding n).map_comp s p).symm.trans
    ((congrArg (fun t : (theta n).hom y y => (embedding n).map t) e).trans
      ((embedding n).map_id y))⟩⟩

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
