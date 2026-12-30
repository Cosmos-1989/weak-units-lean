module
public import Geometry.MonicSpanTest

@[expose] public section

/-! # A strict pushout along a monomorphism computes the derived pushout -/
namespace WeakUnits.Geometry.Sites.Cobase
open CategoryTheory Opposite Limits MorphismProperty
noncomputable section
variable {C : Theta.Cat} {A B R G U V X Y Z : Full C}

theorem derived_of_mono {a : A ⟶ B} {b : A ⟶ X} {c : B ⟶ Y} {d : X ⟶ Y}
    (w : IsPushout a b c d) (m : Mono a) : Derived a b c d :=
  from_one (q := 𝟙 B) (z := 𝟙 Y) w.w m (by intro _ _ f _; infer_instance)
    (fixed _) (Category.comp_id _) w (by simp) (Category.comp_id _) (fixed _)

end
end WeakUnits.Geometry.Sites.Cobase
