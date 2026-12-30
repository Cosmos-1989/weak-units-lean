module
public import Geometry.PositiveRepresentatives
public import Geometry.PureModelValue
public import Geometry.PositiveInjective
public import WeakUnits.FibrantAugmentation

@[expose] public section

/-! # Derived essential image of complete top-truncated models on the pure site -/
namespace WeakUnits.Geometry.Sites.PureAmbient
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive Diagrams
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
noncomputable section
variable {n : ℕ} {X : SSet.{1}} {i : original (diagrams (PureSite.arrows n)) ⟶ X}
    {Z : PositiveDiagram (PureSite.arrows n)}
/-- Membership in the essential image of restriction, tested
after inverting all objectwise weak equivalences of pure diagrams. -/
def PresentedAt (i : original (diagrams (PureSite.arrows n)) ⟶ X)
    (Z : PositiveDiagram (PureSite.arrows n)) : Prop :=
  ∃ F : Full (theta n), Complete F ∧ Truncated F ∧
    Nonempty ((chosenHo i).obj (obj (restrictFull F)) ≅ (chosenHo i).obj (obj Z))

theorem presented_iff (h : IsLocalization (marked (diagrams (PureSite.arrows n))) i)
    (k : Inert.Injective Z) :
    PresentedAt i Z ↔ Nonempty (ObjectPresentation Z) := by
  constructor
  · rintro ⟨F,c,t,e⟩
    obtain ⟨f,w⟩ := (iso_iff h k).mp e
    exact ⟨⟨F,c,t,f,w⟩⟩
  rintro ⟨p⟩
  exact ⟨p.model,p.complete,p.top,(iso_iff h k).mpr ⟨p.map,p.weak⟩⟩

theorem at_index {J : Type} [Category.{0} J]
    {I : Theta.Cat} {W : Wide I} {T : J ⥤ PositiveDiagram W}
    (k : PositiveFibrant T) (x : J) : Inert.Injective (T.obj x) :=
  (Inert.inj_iff _).mpr (Augmented.forget_fibrant (k.value x))

theorem each {J : Type} [Category.{0} J] {T : J ⥤ PositiveDiagram (PureSite.arrows n)}
    (h : IsLocalization (marked (diagrams (PureSite.arrows n))) i)
    (k : PositiveFibrant T) (v : ∀ x, PresentedAt i (T.obj x)) :
    Nonempty (∀ x, ObjectPresentation (T.obj x)) :=
  ⟨fun x => Classical.choice ((presented_iff h (at_index k x)).mp (v x))⟩

end
end WeakUnits.Geometry.Sites.PureAmbient
