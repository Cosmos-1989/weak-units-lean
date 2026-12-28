module
public import WeakUnits.WreathRealization
public import WeakUnits.GlobeLabelNaturality
public import WeakUnits.PresheafIntervals

@[expose] public section

/-! # The joint representation and diagram comparison on the iterated wreath category -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
/-- The same functor reads cells and their equivalence classes on every
globe, including all lower boundary choices. -/
theorem labelled_forward : Labelled forward := by
  refine ⟨fun X => GlobeLabels.canonical X.property,?_⟩
  intro X Y f
  exact ⟨GlobeLabels.on_objects X.property Y.property f.property,
    fun _ x => GlobeLabels.on_one X.property Y.property f.property x,
    fun _ x => GlobeLabels.on_two X.property Y.property f.property x,
    fun _ x => GlobeLabels.on_three X.property Y.property f.property x,
    fun _ x => GlobeLabels.on_four X.property Y.property f.property x⟩

/-- One labelled pair realizes the representatives and compares the
relative categories. Both comparison maps are natural up to homotopy. -/
theorem strict_theta :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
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
  obtain ⟨p,q,h,s⟩ := families diagrams.2
  refine ⟨forward,backward,labelled_forward,detects.1,detects.2,diagrams,
    (fun _ _ _ => (single_refinement.through diagrams).symm),p.val,q.val,
    fun X => ⟨?_,?_⟩,fun X => ⟨?_,?_⟩,?_⟩
  · exact (weak_iff (X := forward.obj (backward.obj X)) (Y := X) (p.val X)).mpr (p.equiv X)
  · exact (weak_iff (X := X) (Y := forward.obj (backward.obj X)) (q.val X)).mpr (q.equiv X)
  · exact Interval.of_related (injective (forward.obj (backward.obj X)).property) (h X)
  · exact Interval.of_related (injective X.property) (s X)
  intro X Y f
  exact ⟨Interval.of_related (injective Y.property) (p.natural f),
    Interval.of_related (injective (forward.obj (backward.obj Y)).property) (q.natural f)⟩

end
end WeakUnits.Theta.Direct
