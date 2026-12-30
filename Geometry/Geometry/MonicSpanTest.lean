module
public import Geometry.MonicSpanFactor

@[expose] public section

/-! # A homotopy pushout test independent of the monic replacement -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}
variable {a : A ⟶ B} {b : A ⟶ X} {c : B ⟶ Y} {d : X ⟶ Y}

/-- For each weakly equivalent monic replacement of the first leg,
the canonical map out of the new colimit must be a weak equivalence. -/
structure Derived (a : A ⟶ B) (b : A ⟶ X) (c : B ⟶ Y) (d : X ⟶ Y) : Prop where
  comm : a ≫ c = b ≫ d
  test {J H : Full C} (i : A ⟶ J) (p : J ⟶ B) (r : J ⟶ H) (s : X ⟶ H) (t : H ⟶ Y) :
    Mono i → pointwise C p → i ≫ p = a → IsPushout i b r s →
      r ≫ t = p ≫ c → s ≫ t = d → pointwise C t

theorem from_one {R G : Full C} {j : A ⟶ R} {q : R ⟶ B}
    {u : R ⟶ G} {v : X ⟶ G} {z : G ⟶ Y}
    (e : a ≫ c = b ≫ d) (m : Mono j) (t : (monomorphisms (Full C)).rlp q)
    (k : pointwise C q) (f : j ≫ q = a) (w : IsPushout j b u v)
    (g : u ≫ z = q ≫ c) (h : v ≫ z = d) (l : pointwise C z) :
    Derived a b c d := by
  refine ⟨e,?_⟩
  intro J H i p r s y mi wp ip po ry sy
  have : HasLiftingProperty i q := t i mi
  have sq : CategoryTheory.CommSq j i q p := ⟨f.trans ip.symm⟩
  have weak : pointwise C sq.lift := cancel_last k (by rw [sq.fac_right]; exact wp)
  have eq : i ≫ sq.lift ≫ u = b ≫ v := by
    rw [← Category.assoc,sq.fac_left,w.w]
  let o := po.desc (sq.lift ≫ u) v eq
  have a₁ : r ≫ o = sq.lift ≫ u := po.inl_desc _ _ _
  have a₂ : s ≫ o = v := po.inr_desc _ _ _
  have box : Cube i b r s j b u v (𝟙 A) sq.lift (𝟙 X) o :=
    ⟨po,w,mi,m,by rw [Category.id_comp,sq.fac_left],by simp,
      a₁.symm,by rw [Category.id_comp,a₂]⟩
  have yz : y = o ≫ z := by
    apply po.hom_ext
    · rw [ry,← Category.assoc,a₁,Category.assoc,g,← Category.assoc,sq.fac_right]
    rw [sy,← Category.assoc,a₂,h]
  rw [yz]
  exact transit (objectwise box (fixed _) weak (fixed _)) l

end
end WeakUnits.Geometry.Sites.Cobase
