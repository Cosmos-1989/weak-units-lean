module
public import WeakUnits.ThetaPresentation

@[expose] public section

/-! # Localization for the models defined by tests on the wreath category -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
variable {n : Nat}
open Rezk Rezk.Kan
open Ordinary (LocalizedInverses)

theorem theta_grid_localizations (n : Nat) :
    ∃ (F : RelFun (spaces n) (Rect.Direct.models n))
      (G : RelFun (Rect.Direct.models n) (spaces n)),
      DetectsWeak F ∧ DetectsWeak G ∧ VerticalEquivalence (nerveMap F) ∧
      VerticalEquivalence (nerveMap G) ∧ LocalizedInverses F G := by
  obtain ⟨F,G,p,q,⟨u⟩,_,⟨a⟩,⟨b⟩⟩ := theta_grid n
  have l : Zigzag (.identity _) (F.follow G) := .step u
  have r : Zigzag (.identity _) (G.follow F) := .join (.step a) (.rev (.step b))
  have d : DiagramInverses F G := ⟨fun _ v => l.pre v,r⟩
  have a := space_laws n
  have b := Tamsamani.direct_laws n
  exact ⟨F,G,p,q,relative_nerve a.compose b.compose l.global_chain r.global_chain,
    relative_nerve b.compose a.compose r.global_chain l.global_chain,
    d.localize_both a b (space_ids n) (Tamsamani.direct_ids n)⟩

/-- The same relative functors realizing the independent statement
give adjoint equivalences on words and the two inverse maps on the
spaces of inverting functors. -/
theorem strict_theta_localizations :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
      LocalizedInverses F G ∧
      (∀ (I : Ordinary.Relative.{0,0}) (A B : RelFun I source),
        Ordinary.Zigzag (A.follow F) (B.follow F) ↔ ∃ M : RelFun I source,
          Nonempty (Ordinary.Change M A) ∧ Nonempty (Ordinary.Change M B)) ∧
      ∃ (p : ∀ X, (spaces 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (spaces 4).Hom X (F.obj (G.obj X))),
        (∀ X, (spaces 4).weak (p X) ∧ (spaces 4).weak (q X)) ∧
        (∀ X, Interval ((p X).thenMap (q X)) (Transform.id _) ∧
          Interval ((q X).thenMap (p X)) (Transform.id _)) ∧
        ∀ {X Y} (f : (spaces 4).Hom X Y),
          Interval ((F.map (G.map f)).thenMap (p Y)) ((p X).thenMap f) ∧
          Interval (f.thenMap (q Y)) ((q X).thenMap (F.map (G.map f))) := by
  obtain ⟨F,G,l,a,b,d,r,pq⟩ := strict_theta
  exact ⟨F,G,l,a,b,d,d.localize_both laws (space_laws 4) ids (space_ids 4),r,pq⟩

end
end WeakUnits.Theta.Direct
