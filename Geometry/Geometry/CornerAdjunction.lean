module
public import Geometry.LiftOnUnion

@[expose] public section

/-! # Adjunction of lifting problems for a simplicial tensor and the enriched restriction -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)

theorem compatible (t : L ⟶ matching u p) :
    (t ≫ first u p) ≫ post A p = (t ≫ second u p) ≫ pre u Y := by
  rw [Category.assoc, Category.assoc]
  exact congrArg (t ≫ ·) pullback.condition

theorem restriction_lifts (m : Mono u) (n : Mono i)
    (w : HasLiftingProperty (corner u i) p) : HasLiftingProperty i (restriction u p) := by
  constructor
  intro s t q
  have e : s ≫ pre u X = i ≫ (t ≫ first u p) := by
    rw [← restrict_fst u p,← Category.assoc,q.w,Category.assoc]
  have a : s ≫ post B p = i ≫ (t ≫ second u p) := by
    rw [← restrict_snd u p,← Category.assoc,q.w,Category.assoc]
  obtain ⟨z,l,r,b⟩ := lift_rect u i p m n w (represent B X K s)
    (represent A X L (t ≫ first u p)) (represent B Y L (t ≫ second u p))
    (congrArg (represent A X K) e) (congrArg (represent B Y K) a)
    (congrArg (represent A Y L) (compatible u p t))
  obtain ⟨v,rfl⟩ := (represent B X L).surjective z
  refine ⟨⟨v,(represent B X K).injective l,?_⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc]
    change v ≫ (restriction u p ≫ first u p) = _
    rw [restrict_fst]
    exact (represent A X L).injective r
  · rw [Category.assoc]
    change v ≫ (restriction u p ≫ second u p) = _
    rw [restrict_snd]
    exact (represent B Y L).injective b

end PushoutProduct
end
end WeakUnits.Geometry.Sites
