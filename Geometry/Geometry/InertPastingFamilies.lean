module
public import Geometry.DerivedSegalReplacement
public import Geometry.PastingEquivalences

@[expose] public section

/-! # Lifting simplicial families on the full site using the derived unit on globes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open Presented
variable {U V T : Full (theta d)}

def Extends (v : U ⟶ V) (T : Full (theta d)) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L) [Mono i]
    (p : tensor V K ⟶ T) (q : tensor U L ⟶ T),
    tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 U) i ≫ q →
    ∃ u : tensor V L ⟶ T, tensorMap (𝟙 V) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

theorem extends_of_pre {v : U ⟶ V} (h : Small.Trivial (pre v T)) :
    Extends v T := by
  intro K L i m p q e
  obtain ⟨a,rfl⟩ := (represent V T K).surjective p
  obtain ⟨b,rfl⟩ := (represent U T L).surjective q
  have : HasLiftingProperty i (pre v T) := h i m
  have s : CommSq a i (pre v T) b := by
    constructor
    apply (represent U T K).injective
    rw [precompose,parameter]
    exact e
  refine ⟨represent V T L s.lift,?_,?_⟩
  · rw [← parameter,s.fac_left]
  rw [← precompose,s.fac_right]

theorem direct {v : U ⟶ V} (t : PastingStep.Tested v)
    (k : Sites.Fibrant T) (s : Right.segal (outer T)) :
    Small.Trivial (pre v T) ∧ Extends v T :=
  let h := t.lifting T ((SegalSpace.local_iff _ T).mpr ((full_iff _ k).mp s))
  ⟨h,extends_of_pre h⟩

theorem derived {v : U ⟶ V} (t : PastingStep.Tested v)
    (s : Right.segal (outer T)) :
    Small.Trivial (pre v (replace T)) ∧ Extends v (replace T) :=
  let h := t.lifting _ ((SegalSpace.local_iff _ _).mpr ((resolved_iff _).mp s))
  ⟨h,extends_of_pre h⟩

end Inert
end
end WeakUnits.Geometry.Sites
