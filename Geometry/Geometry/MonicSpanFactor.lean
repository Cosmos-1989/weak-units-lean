module
public import Geometry.InvariantPushouts
public import Geometry.LocalLiftingClass

@[expose] public section

/-! # Monic span replacements in the injective model -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}

theorem split_leg (a : A ⟶ B) :
    ∃ (R : Full C) (i : A ⟶ R) (p : R ⟶ B), Mono i ∧
      (monomorphisms (Full C)).rlp p ∧ pointwise C p ∧ i ≫ p = a := by
  have := Recognition.first C
  let t := factorizationData (monomorphisms (Full C)) (monomorphisms (Full C)).rlp a
  exact ⟨_,t.i,t.p,t.hi,t.hp,(Presented.basic_iff _).mp
    (Recognition.trivial_inverted _ _ t.hp),t.fac⟩

theorem fixed (X : Full C) : pointwise C (𝟙 X) := by
  apply (Presented.basic_iff _).mp
  exact Recognition.trivial_inverted _ _ (by intro _ _ f _; infer_instance)

theorem transit {p : A ⟶ B} {q : B ⟶ X} (m : pointwise C p) (n : pointwise C q) :
    pointwise C (p ≫ q) := by
  have := Recognition.three (Presented.fibrantDiagrams C)
  exact (Presented.basic_iff _).mp ((Presented.fibrantDiagrams C).tested.comp_mem _ _
    ((Presented.basic_iff _).mpr m) ((Presented.basic_iff _).mpr n))

theorem cancel_last {p : A ⟶ B} {q : B ⟶ X} (n : pointwise C q)
    (w : pointwise C (p ≫ q)) : pointwise C p := by
  have := Recognition.three (Presented.fibrantDiagrams C)
  exact (Presented.basic_iff _).mp ((Presented.fibrantDiagrams C).tested.of_postcomp _ _
    ((Presented.basic_iff _).mpr n) ((Presented.basic_iff _).mpr w))

theorem monic_change {a : A ⟶ B} {b : A ⟶ X} {c : B ⟶ Y} {d : X ⟶ Y}
    (h : IsPushout a b c d) (m : Mono a) : Mono d := by
  have := Recognition.closed C
  exact (monomorphisms (Full C)).of_isPushout h.flip m

end
end WeakUnits.Geometry.Sites.Cobase
