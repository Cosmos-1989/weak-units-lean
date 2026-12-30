module
public import Geometry.WallReplacement

@[expose] public section

/-! # A monic model of the two pushouts with a common boundary -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}
variable {a : A ⟶ R} {w : A ⟶ B} {i : R ⟶ U} {j : B ⟶ U}
    {z : R ⟶ G} {r : G ⟶ V} {s : B ⟶ V} {t : U ⟶ V}

theorem change_pair (h : IsPushout a w i j) (k : IsPushout (a ≫ z) w r s)
    (e : i ≫ t = z ≫ r) (f : j ≫ t = s) (m : Mono a) (n : Mono (a ≫ z)) :
    ∃ (L H : Full C) (i' : R ⟶ L) (r' : G ⟶ H) (t' : L ⟶ H) (u : L ⟶ U) (v : H ⟶ V),
      IsPushout i' z t' r' ∧ Mono i' ∧ pointwise C u ∧ pointwise C v ∧
        i' ≫ u = i ∧ r' ≫ v = r ∧ t' ≫ v = u ≫ t := by
  obtain ⟨D,b,p,l,_,q,c⟩ := split_leg w
  obtain ⟨L,i',j',u,h',mi,wu,iu,ju⟩ := change_side h m l q c
  obtain ⟨H,r',s',v,k',_,wv,rv,sv⟩ := change_side k n l q c
  have g : a ≫ z ≫ r' = b ≫ s' := by rw [← Category.assoc,k'.w]
  let t' := h'.desc (z ≫ r') s' g
  have e' : i' ≫ t' = z ≫ r' := h'.inl_desc _ _ _
  have f' : j' ≫ t' = s' := h'.inr_desc _ _ _
  refine ⟨L,H,i',r',t',u,v,cancel_wall h' k' e' f',mi,wu,wv,iu,rv,?_⟩
  apply h'.hom_ext
  · rw [← Category.assoc,e',Category.assoc,rv,← Category.assoc i',iu,e]
  rw [← Category.assoc,f',sv,← Category.assoc,ju,Category.assoc,f]

end
end WeakUnits.Geometry.Sites.Cobase
