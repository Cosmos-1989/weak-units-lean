module
public import Geometry.PositiveRepresentatives
public import WeakUnits.PositiveHomTheorem

@[expose] public section

/-! # Equality in any presentation implies equality of mapping components -/
namespace WeakUnits.Geometry.Sites.PureAmbient
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {A B Z : PositiveDiagram W}
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {X : SSet.{1}} {i : original (diagrams W) ⟶ X}
/-- The localization forgets the representative but retains the
connected component in the space of coherent labellings. -/
theorem same_class (m : IsLocalization (marked (diagrams W)) i)
    (h : Inert.Injective Z) {f g : A ⟶ Z}
    (e : (chosenHo i).map (X := obj A) (Y := obj Z) f =
      (chosenHo i).map (X := obj A) (Y := obj Z) g) :
    ((readPositive A).maps (readPositive Z)).cls (readPositiveMap f).plain =
      ((readPositive A).maps (readPositive Z)).cls (readPositiveMap g).plain := by
  have := chosen_equivalence m
  rw [← chosen_factor m] at e
  have j : (diagrams W).embed.map f = (diagrams W).embed.map g :=
    (chosenWords m).map_injective (X := (includeWords _).obj (obj A))
      (Y := (includeWords _).obj (obj Z)) (a₁ := (includeWords _).map (X := obj A) (Y := obj Z) f)
      (a₂ := (includeWords _).map (X := obj A) (Y := obj Z) g) e
  apply Derived.equal_classes ((Inert.inj_iff _).mp h)
  exact congrArg (readAll W).induced.map j

end
end WeakUnits.Geometry.Sites.PureAmbient
