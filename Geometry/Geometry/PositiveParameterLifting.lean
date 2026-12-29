module
public import Geometry.SmallLifting
public import Geometry.ActualRepresentableMaps
public import Geometry.GenuineSiteResolution

@[expose] public section

/-! # Actual parametrized lifting conditions for a map on the positive site -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open PureSite
variable {x : Pos W} {A : Part (yo (C := Augmented.cat W) (some x))}
open Diagrams.Families (tensorValue tensorMap)
variable {F G T : PositiveDiagram W} {K L : SSet.{0}}

def Local (v : F ⟶ G) (T : PositiveDiagram W) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L) [Mono i]
    (p : tensorValue G K ⟶ T) (q : tensorValue F L ⟶ T),
    tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 F) i ≫ q →
    ∃ u : tensorValue G L ⟶ T, tensorMap (𝟙 G) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

theorem local_of_trivial (A : Part (yo (C := Augmented.cat W) (some x)))
    (h : Small.Trivial (restrictTo (top A) T)) :
    Local (actualInclusion (face A)) T := by
  intro K L i m p q e
  obtain ⟨a,rfl⟩ := (onDisk x T K).surjective p
  obtain ⟨b,rfl⟩ := (represent (noExtra A) T L).surjective q
  have : HasLiftingProperty i (restrictTo (top A) T) := h i m
  have s : CommSq a i (restrictTo (top A) T) b := by
    constructor
    apply (represent (noExtra A) T K).injective
    rw [onDisk_restrict,changeParam]
    exact e
  refine ⟨onDisk x T L s.lift,?_,?_⟩
  · rw [← onDisk_param,s.fac_left]
  rw [← onDisk_restrict,s.fac_right]

end Inert
end
end WeakUnits.Geometry.Sites
