module
public import Geometry.WallComparison

@[expose] public section

/-! # Homotopy pushouts across a common wall followed by a monic attachment -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}
variable {a : A ⟶ R} {w : A ⟶ B} {i : R ⟶ U} {j : B ⟶ U}
    {z : R ⟶ G} {r : G ⟶ V} {s : B ⟶ V} {t : U ⟶ V}

/-- Both legs into the pieces are monic. No such assumption is made
on the attaching map from the common boundary to the old part. -/
theorem derived_paste {l : U ⟶ X} {x : X ⟶ Y} {y : V ⟶ Y}
    (h : IsPushout a w i j) (k : IsPushout (a ≫ z) w r s)
    (e : i ≫ t = z ≫ r) (f : j ≫ t = s) (m : Mono a) (n : Mono (a ≫ z))
    (g : IsPushout l t x y) (ml : Mono l) :
    Derived (i ≫ l) z x (r ≫ y) := by
  obtain ⟨L,H,i',r',t',u,v,po,mi,wu,wv,iu,rv,tv⟩ := change_pair h k e f m n
  obtain ⟨J,p,q,mp,hq,wq,pq⟩ := split_leg (u ≫ l)
  have f₁ : p ≫ q ≫ x = t' ≫ v ≫ y := by
    rw [← Category.assoc,pq,Category.assoc,g.w,← Category.assoc t',tv,Category.assoc]
  have w' := IsPushout.of_hasPushout p t'
  let o := w'.desc (q ≫ x) (v ≫ y) f₁
  have f₂ : pushout.inl p t' ≫ o = q ≫ x := w'.inl_desc _ _ _
  have f₃ : pushout.inr p t' ≫ o = v ≫ y := w'.inr_desc _ _ _
  have box : Cube _ _ _ _ _ _ _ _ u q v o :=
    ⟨w',g,mp,ml,pq.symm,tv.symm,f₂.symm,f₃.symm⟩
  have E : (i ≫ l) ≫ x = z ≫ r ≫ y := by
    rw [Category.assoc,g.w,← Category.assoc,e,Category.assoc]
  have N : Mono (i' ≫ p) := inferInstance
  refine from_one E N hq wq ?_ (po.paste_horiz w') f₂ ?_ (objectwise box wu wq wv)
  · rw [Category.assoc,pq,← Category.assoc,iu]
  rw [Category.assoc,f₃,← Category.assoc,rv]

end
end WeakUnits.Geometry.Sites.Cobase
