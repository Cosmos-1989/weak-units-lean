module
public import Geometry.MonicSpanTest

@[expose] public section

/-! # Fibrant pullback models and invariance at the apex -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}
variable {a : A ⟶ B} {b : A ⟶ X} {c : B ⟶ Y} {d : X ⟶ Y}

theorem Derived.augment (w : Derived a b c d) {f : Y ⟶ Z} (u : pointwise C f) :
    Derived a b (c ≫ f) (d ≫ f) := by
  refine ⟨by rw [← Category.assoc,w.comm,Category.assoc],?_⟩
  intro J H i p r s t mi wp ip po rt st
  have e : i ≫ p ≫ c = b ≫ d := by rw [← Category.assoc,ip,w.comm]
  let v := po.desc (p ≫ c) d e
  have rv : r ≫ v = p ≫ c := po.inl_desc _ _ _
  have sv : s ≫ v = d := po.inr_desc _ _ _
  have tv : t = v ≫ f := by
    apply po.hom_ext
    · rw [rt,← Category.assoc r,rv,Category.assoc]
    rw [st,← Category.assoc,sv]
  rw [tv]
  exact transit (w.test i p r s v mi wp ip po rv sv) u

theorem Derived.model (w : Derived a b c d) :
    ∃ (J H : Full C) (i : A ⟶ J) (p : J ⟶ B) (r : J ⟶ H) (s : X ⟶ H) (t : H ⟶ Y),
      Mono i ∧ pointwise C p ∧ i ≫ p = a ∧ IsPushout i b r s ∧
      r ≫ t = p ≫ c ∧ s ≫ t = d ∧ pointwise C t ∧
      ∀ L, Fibrant L → FibrantSquare (pre r L) (pre s L) (pre i L) (pre b L) := by
  obtain ⟨J,i,p,m,_,k,v⟩ := split_leg a
  have e : i ≫ p ≫ c = b ≫ d := by rw [← Category.assoc,v,w.comm]
  have po := IsPushout.of_hasPushout i b
  refine ⟨_,_,i,p,_,_,po.desc (p ≫ c) d e,m,k,v,po,po.inl_desc _ _ _,
    po.inr_desc _ _ _,w.test _ _ _ _ _ m k v po (po.inl_desc _ _ _) (po.inr_desc _ _ _),
    fun _ h => fibrant_square po m h⟩

end
end WeakUnits.Geometry.Sites.Cobase
