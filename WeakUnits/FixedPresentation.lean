module
public import WeakUnits.ThetaPresentation

@[expose] public section

/-! # The independent comparison for a prescribed pair of functors -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section

/-- Keep the witnesses in the joint statement of Theorems 1.1 and 1.2 fixed. -/
def Presentation (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source) : Prop :=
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
      Interval (f.thenMap (q Y)) ((q X).thenMap (F.map (G.map f)))

variable {F H : RelFun source (spaces 4)} {G : RelFun (spaces 4) source}

theorem presentation_of (l : Labelled F) (u : DetectsWeak F) (v : DetectsWeak G)
    (d : DiagramInverses F G) : Presentation F G := by
  obtain ⟨p,q,h,s⟩ := families d.2
  refine ⟨l,u,v,d,
    (fun _ _ _ => (single_refinement.through d).symm),p.val,q.val,
    fun X => ⟨?_,?_⟩,fun X => ⟨?_,?_⟩,?_⟩
  · exact (weak_iff (X := F.obj (G.obj X)) (Y := X) (p.val X)).mpr (p.equiv X)
  · exact (weak_iff (X := X) (Y := F.obj (G.obj X)) (q.val X)).mpr (q.equiv X)
  · exact Interval.of_related (injective (F.obj (G.obj X)).property) (h X)
  · exact Interval.of_related (injective X.property) (s X)
  intro X Y f
  exact ⟨Interval.of_related (injective Y.property) (p.natural f),
    Interval.of_related (injective (F.obj (G.obj Y)).property) (q.natural f)⟩

theorem original : Presentation forward backward :=
  presentation_of labelled_forward detects.1 detects.2 diagrams

/-- The same strict section works after an objectwise weak natural change
of the realization. The prescribed labels will be transported separately. -/
theorem Presentation.change (w : Change F H) (l : Labelled H)
    (p : Presentation F G) : Presentation H G := by
  obtain ⟨_,a,b,⟨u,v⟩,_⟩ := p
  refine presentation_of l ?_ b ⟨fun I A => (u I A).join (((Zigzag.step w).post G).pre A),
    v.join ((Zigzag.step w).pre G)⟩
  intro X Y f
  refine ⟨fun h => (a f).mp ?_,H.weak f⟩
  apply (space_laws 4).cancel (w.weak Y)
  rw [w.natural]
  exact (space_laws 4).compose (w.weak X) h

end
end WeakUnits.Theta.Direct
