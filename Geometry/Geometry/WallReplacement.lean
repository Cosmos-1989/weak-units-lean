module
public import Geometry.CocartesianModels
public import WeakUnits.PushoutPasting

@[expose] public section

/-! # Replacing a possibly non-injective boundary map by a monomorphism -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}

variable {a : A ⟶ R} {w : A ⟶ B} {i : R ⟶ U} {j : B ⟶ U}

theorem change_side (h : IsPushout a w i j) (m : Mono a)
    {b : A ⟶ X} {p : X ⟶ B} (n : Mono b) (k : pointwise C p) (e : b ≫ p = w) :
    ∃ (L : Full C) (r : R ⟶ L) (s : X ⟶ L) (u : L ⟶ U),
      IsPushout a b r s ∧ Mono r ∧ pointwise C u ∧ r ≫ u = i ∧ s ≫ u = p ≫ j := by
  have po := IsPushout.of_hasPushout a b
  have f : a ≫ i = b ≫ p ≫ j := by rw [← Category.assoc,e,h.w]
  let u := po.desc i (p ≫ j) f
  have l : pushout.inl a b ≫ u = i := po.inl_desc _ _ _
  have r : pushout.inr a b ≫ u = p ≫ j := po.inr_desc _ _ _
  have box : Cube _ _ _ _ _ _ _ _ (𝟙 A) (𝟙 R) p u :=
    ⟨po,h,m,m,by simp,by rw [Category.id_comp,e],by rw [Category.id_comp,l],r.symm⟩
  exact ⟨_,_,_,u,po,monic_change po.flip n,objectwise box (fixed _) (fixed _) k,l,r⟩

theorem cancel_wall {z : R ⟶ G} {r : G ⟶ V} {s : B ⟶ V} {t : U ⟶ V}
    (h : IsPushout a w i j) (k : IsPushout (a ≫ z) w r s)
    (e : i ≫ t = z ≫ r) (f : j ≫ t = s) : IsPushout i z t r := by
  subst s
  exact pushout_of_read (((read_pushout h).right_of_composite
    (p := readMap z) (q := readMap t) (read_pushout k) (congrArg readMap e.symm)).flip)

end
end WeakUnits.Geometry.Sites.Cobase
