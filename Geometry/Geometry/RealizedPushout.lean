module
public import Geometry.PushoutPresheaves

@[expose] public section

/-! # Pointwise pushouts before and after geometric realization -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

theorem at_shape (w : IsPushout a b c d) (x : (Shape C)ᵒᵖ) :
    IsPushout (a.app x) (b.app x) (c.app x) (d.app x) :=
  w.map ((evaluation (Shape C)ᵒᵖ SSet.{0}).obj x)

theorem at_space (w : IsPushout a b c d) (x : (Shape C)ᵒᵖ) :
    IsPushout (SSet.toTop.map (a.app x)) (SSet.toTop.map (b.app x))
      (SSet.toTop.map (c.app x)) (SSet.toTop.map (d.app x)) :=
  (at_shape w x).map SSet.toTop

structure Shapes (a : F ⟶ G) (b : F ⟶ H) (c : G ⟶ K) (d : H ⟶ K) : Prop where
  presheaves : IsPushout a b c d
  simplices : ∀ x, IsPushout (a.app x) (b.app x) (c.app x) (d.app x)
  spaces : ∀ x, IsPushout (SSet.toTop.map (a.app x)) (SSet.toTop.map (b.app x))
    (SSet.toTop.map (c.app x)) (SSet.toTop.map (d.app x))

theorem shapes (w : IsPushout a b c d) : Shapes a b c d :=
  ⟨w,at_shape w,at_space w⟩

end
end WeakUnits.Geometry.Sites
