module
public import WeakUnits.FourPresentation

@[expose] public section

/-! # Localization with four-fold representatives -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
open Tamsamani (DetectsWeak)
open Theta.Positive.Rect
open Theta.Positive.Rect.Direct (models)
noncomputable section

/-- With the same representatives and maps, the functors induce
two-sided equivalences of the localizations. -/
theorem four_localizations :
    ∃ (F : RelFun source (models 4)) (G : RelFun (models 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧ LocalizedInverses F G ∧
      ∃ (p : ∀ X, (models 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (models 4).Hom X (F.obj (G.obj X))),
        (∀ X, (models 4).weak (p X) ∧ (models 4).weak (q X)) ∧
        (∀ X t, Pasting.Homotopic (((p X).thenMap (q X)).val t) (Pasting.identity _) ∧
          Pasting.Homotopic (((q X).thenMap (p X)).val t) (Pasting.identity _)) ∧
        ∀ {X Y} (f : (models 4).Hom X Y) t,
          Pasting.Homotopic (((F.map (G.map f)).thenMap (p Y)).val t)
            (((p X).thenMap f).val t) := by
  obtain ⟨F,G,a,b,d,pq⟩ := presentation_diagrams
  exact ⟨F,G,a,b,d,d.localize_both laws (Tamsamani.direct_laws 4)
    ids (Tamsamani.direct_ids 4),pq⟩

end
end WeakUnits.Cells.Algebraic
