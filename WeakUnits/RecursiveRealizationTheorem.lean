module
public import WeakUnits.DisplayedActions
public import WeakUnits.IndependentLayerHoms

@[expose] public section

/-! # The marked and recursive realizations of Proposition 7.4 with an action on all strict maps -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

open Theta.Positive (Related)

theorem characterized (P : Display A) (Q : Display B) (f : Arrow A B) (u : Transform P.obj Q.obj) :
    Related u (P.action Q f) ↔
      (Display.labels A Q).cls (P.selected Q u) = (Display.labels A Q).cls (Q.specified f) := by
  rw [← P.represents_iff Q]
  have k := P.action_represents Q f
  exact ⟨fun e => (e.pre P.compare).trans k,fun e => P.unique Q e k⟩

theorem recursive_objects (A : Model n) :
    let P := recursive A
    (truncated n).contains P.obj ∧
    (A.val.label .unit).seq (arrow (site n) P.compare) = P.label ∧
    Pointwise P.compare ∧ Assembly.succeeds (A.val.marks .unit) P.label ∧
    Related (P.action P (Arrow.id A)) (Transform.id _) :=
  ⟨(recursive A).truncated_obj,(recursive A).agrees,(recursive A).weak,
    (recursive A).presents,(recursive A).action_one⟩

theorem recursive_morphisms (f : Arrow A B) :
    let P := recursive A
    let Q := recursive B
    let p := P.action Q f
    Pasting.Fillers.Acyclic (P.lifts Q f) ∧
    (Pointwise p ↔ f.read.DK) ∧
    Related (P.compare.thenMap p) (f.send.thenMap Q.compare) ∧
    (∀ u : Transform P.obj Q.obj, Related u p ↔
      (Display.labels A Q).cls (P.selected Q u) = (Display.labels A Q).cls (Q.specified f)) ∧
    ∀ {D : Model n} (g : Arrow B D),
      Related (P.action (recursive D) (f.seq g)) (p.thenMap (Q.action (recursive D) g)) :=
  ⟨Display.contractible _ _ _,Display.action_criterion _ _ _,Display.action_represents _ _ _,
    characterized _ _ f,fun g => Display.action_comp _ _ _ f g⟩

end
end WeakUnits.Cells.Native.Globular
