module
public import Geometry.CornerEquivalences

@[expose] public section

/-! # Lifting across the union of the parameter and presheaf faces -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)

theorem lift_rect (m : Mono u) (n : Mono i) (w : HasLiftingProperty (corner u i) p)
    (t : tensor B K ⟶ X) (l : tensor A L ⟶ X) (r : tensor B L ⟶ Y)
    (e : tensorMap u (𝟙 K) ≫ t = tensorMap (𝟙 A) i ≫ l)
    (a : t ≫ p = tensorMap (𝟙 B) i ≫ r)
    (b : l ≫ p = tensorMap u (𝟙 L) ≫ r) :
    ∃ z : tensor B L ⟶ X, tensorMap (𝟙 B) i ≫ z = t ∧
      tensorMap u (𝟙 L) ≫ z = l ∧ z ≫ p = r := by
  have q := push u i m n
  have sq : CommSq (q.desc t l e) (corner u i) p r := by
    constructor
    apply q.hom_ext
    · rw [← Category.assoc,q.inl_desc,← Category.assoc,edge_eq,a]
    · rw [← Category.assoc,q.inr_desc,← Category.assoc,side_eq,b]
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · rw [← edge_eq u i,Category.assoc,sq.fac_left,q.inl_desc]
  · rw [← side_eq u i,Category.assoc,sq.fac_left,q.inr_desc]

abbrev matching := pullback (post A p) (pre u Y)
abbrev first : matching u p ⟶ Mapping A X := pullback.fst _ _
abbrev second : matching u p ⟶ Mapping B Y := pullback.snd _ _

def restriction : Mapping B X ⟶ matching u p :=
  pullback.lift (pre u X) (post B p) (by rfl)

theorem restrict_fst : restriction u p ≫ first u p = pre u X := pullback.lift_fst _ _ _
theorem restrict_snd : restriction u p ≫ second u p = post B p := pullback.lift_snd _ _ _

end PushoutProduct
end
end WeakUnits.Geometry.Sites
