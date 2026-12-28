module
public import WeakUnits.DirectThetaLocalization

@[expose] public section

/-! # Realizing the chosen strict object on every globe and every pasting diagram -/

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
open Rewriting.Construction.Tower.Replacement (models)
open Cells.Native.FourNerve (real)

open Cells.Native.FourNerve (action Recursive)

theorem on_maps {A B : source.Obj} (f : source.Hom A B) :
    forward.map f = action f.property := rfl

/-- The strict object and the maps are functorial before taking homotopy
classes. Both comparison families respect every map of Θ₄-spaces up
to homotopy of transformations over the entire indexing category. -/
theorem representatives :
    ∃ (p : ∀ X : (spaces 4).Obj, Transform (real (backward.obj X).val) X.val)
      (q : ∀ X : (spaces 4).Obj, Transform X.val (real (backward.obj X).val)),
      (∀ X, Recursive (backward.obj X).val ∧
        (spaces 4).weak (a := forward.obj (backward.obj X)) (b := X) (p X) ∧
        (spaces 4).weak (a := X) (b := forward.obj (backward.obj X)) (q X) ∧
        Related ((p X).thenMap (q X)) (Transform.id _) ∧
        Related ((q X).thenMap (p X)) (Transform.id _)) ∧
      ∀ {X Y} (f : (spaces 4).Hom X Y),
        Related ((action (backward.map f).property).thenMap (p Y)) ((p X).thenMap f) ∧
        Related (f.thenMap (q Y)) ((q X).thenMap (action (backward.map f).property)) := by
  obtain ⟨p,q,h,k⟩ := families diagrams.2
  refine ⟨p.val,q.val,fun X => ⟨(backward.obj X).property.recursive,?_,?_,h X,k X⟩,?_⟩
  · exact (weak_iff (X := forward.obj (backward.obj X)) (Y := X) (p.val X)).mpr (p.equiv X)
  · exact (weak_iff (X := X) (Y := forward.obj (backward.obj X)) (q.val X)).mpr (q.equiv X)
  intro X Y f
  exact ⟨p.natural f,q.natural f⟩

/-- One span suffices on the strict side, uniformly over the indexing
category of the input diagram. -/
theorem uniform {I : Ordinary.Relative.{0,0}} (u : RelFun I source) :
    ∃ M : RelFun I source, Nonempty (Ordinary.Change M u) ∧
      Nonempty (Ordinary.Change M (u.follow (forward.follow backward))) :=
  section_span u

end
end WeakUnits.Theta.Direct
