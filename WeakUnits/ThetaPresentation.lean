module
public import WeakUnits.ThetaToGrid
public import WeakUnits.CellwiseRepresentation
public import WeakUnits.FourPresentation
public import WeakUnits.RealizedDiagramSpans

@[expose] public section

/-! # The joint representation and diagram comparison on the iterated wreath category -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
variable {n : Nat}

theorem injective {T : Pre (theta n)} (h : Models T) : InjectiveFibrant T :=
  ((models_iff T).mp h).1.fibrant.injective

theorem weak_iff {X Y : (spaces n).Obj} (f : (spaces n).Hom X Y) :
    (spaces n).weak f ↔ ∀ i, HEquiv (f.val i) :=
  forall_congr' fun i => Pasting.weakMap_detect
    ((Pasting.cylinder_iff _).mpr (object_kan (injective X.property) i))
    ((Pasting.cylinder_iff _).mpr (object_kan (injective Y.property) i))

def forgetTest (n : Nat) : RelFun (spaces n) (Multi.diagrams (Models (n := n))) where
  obj x := x
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := X) (Y := Y) f).mp

theorem families {M : RelFun (spaces n) (spaces n)} (h : Zigzag (.identity _) M) :
    ∃ (p : HomotopyChange (P := Models) M.toFun (RelFun.identity (spaces n)).toFun)
      (q : HomotopyChange (P := Models) (RelFun.identity (spaces n)).toFun M.toFun),
      (∀ a, Related ((p.val a).thenMap (q.val a)) (Transform.id _)) ∧
      (∀ a, Related ((q.val a).thenMap (p.val a)) (Transform.id _)) :=
  HomotopyChange.both (fun _ => injective) (h.post (forgetTest n))

/-- The same pair realizes the representatives and compares the relative
categories. The maps from the representatives are natural up to homotopy. -/
theorem strict_theta :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
      (∀ (I : Ordinary.Relative.{0,0}) (A B : RelFun I source),
        Ordinary.Zigzag (A.follow F) (B.follow F) ↔ ∃ M : RelFun I source,
          Nonempty (Ordinary.Change M A) ∧ Nonempty (Ordinary.Change M B)) ∧
      ∃ (p : ∀ X, (spaces 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (spaces 4).Hom X (F.obj (G.obj X))),
        (∀ X, (spaces 4).weak (p X) ∧ (spaces 4).weak (q X)) ∧
        (∀ X t, Pasting.Homotopic (((p X).thenMap (q X)).val t) (Pasting.identity _) ∧
          Pasting.Homotopic (((q X).thenMap (p X)).val t) (Pasting.identity _)) ∧
        ∀ {X Y} (f : (spaces 4).Hom X Y) t,
          Pasting.Homotopic (((F.map (G.map f)).thenMap (p Y)).val t)
            (((p X).thenMap f).val t) := by
  have p : ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G := by
    rw [spaces_eq]
    exact ⟨realize,choose,reflects.1,reflects.2,theta_diagrams⟩
  obtain ⟨F,G,e,k,d⟩ := p
  obtain ⟨p,q,h,s⟩ := families d.2
  refine ⟨F,G,e,k,d,(fun _ _ _ => (single_refinement.through d).symm),p.val,q.val,fun X => ⟨?_,?_⟩,fun X t => ⟨?_,?_⟩,?_⟩
  · exact (weak_iff (X := F.obj (G.obj X)) (Y := X) (p.val X)).mpr (p.equiv X)
  · exact (weak_iff (X := X) (Y := F.obj (G.obj X)) (q.val X)).mpr (q.equiv X)
  · exact Rect.Direct.component (p := (p.val X).thenMap (q.val X)) (q := Transform.id _) (h X) t
  · exact Rect.Direct.component (p := (q.val X).thenMap (p.val X)) (q := Transform.id _) (s X) t
  intro X Y f t
  exact Rect.Direct.component (p := (F.map (G.map f)).thenMap (p.val Y))
    (q := (p.val X).thenMap f) (p.natural f) t

end
end WeakUnits.Theta.Direct
