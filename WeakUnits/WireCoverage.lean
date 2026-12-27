module
public import WeakUnits.ComparisonWithUnits

@[expose] public section

/-! # Choosing all weak unit letters from coverage of two-cells at a fixed loop -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

namespace Values
variable (v : Values (paths E) Y)

def wire (j : Fin 2) (e : Sigma E) : (Y.obj (Fold.small diskPair)).obj 0 :=
  (v.images j).val (Subst.lower (v.letters j)
    ((pureNerve (two (Loops E))).res (Fold.face diskPair false) (blank e))
    ((on_skeleton _).mp (on_boundary (blank e) _ (face_on false))).2) trivial

def unitLetters (p : ∀ j e, v.letters j (loop e)) : v.Units
  | j, _, .atWire e => p j e

theorem at_wire (η : v.Units) (j : Fin 2) (e : Sigma E) :
    (Fold.projection diskPair Y).app (v.point η (blank e) j) =
      (Fold.diagonal diskPair Y).app (v.wire j e) := by
  apply Fold.detect
  intro i
  refine Eq.trans ?_ (Fold.diagonal_value diskPair (Y := Y) _ i).symm
  let f := Subst.rename (η j)
  let a := (pureNerve (two (Loops E))).res (Fold.face diskPair false) (blank e)
  have h : (pureNerve (two (Loops E))).res (Fold.face diskPair i) (blank e) = a := by
    cases i
    · rfl
    exact (blank_faces e).symm
  exact ((v.images j).natural _ (f.word (blank e)) trivial).symm.trans
    ((v.images j).congr _ _ (((f.nerve.natural _ (blank e)).symm.trans
      (congrArg f.nerve.app h)).trans (f.lower_eq _ _).symm))

abbrev value (j : Fin 2) (e : Sigma E) (a : v.letters j (loop e)) :=
  (v.images j).val ((letters₂ (v.letters j)).letter ⟨_,a⟩) trivial

theorem value_at (η : v.Units) (j : Fin 2) (e : Sigma E) :
    v.point η (blank e) j = v.value j e (η j _ (.atWire e)) :=
  (v.images j).congr _ _ (on_letter (η j) ⟨_,Loops.atWire e⟩)

/-- Only surjectivity on components at loop boundaries is used. -/
def CoversLoops : Prop :=
  ∀ j e (t : (Y.obj (Fold.large diskPair)).obj 0),
    (Fold.projection diskPair Y).app t = (Fold.diagonal diskPair Y).app (v.wire j e) →
    ∃ a, Pasting.Arc.Rel (Fold.projection diskPair Y) t (v.value j e a)

variable {X : Pre (theta 2)} (q : Presents X Y)

theorem units_exist (k : InjectiveFibrant X) (c : v.CoversLoops) :
    ∃ η, v.Identities q η := by
  obtain ⟨L⟩ := Fold.lift_exists diskPair q k
  have s (j e) := congrArg (fun f => Pasting.Map.app f (v.wire j e)) L.over
  have p (j e) := c j e _ (s j e)
  let η := v.unitLetters (fun j e => (p j e).choose)
  refine ⟨η,fun j e => (Fold.lift_iff diskPair q L (v.at_wire η j e)).mpr ?_⟩
  rw [v.value_at]
  exact (p j e).choose_spec


end Values

end Comparison

end
end WeakUnits.Cells.Plane
