module
public import WeakUnits.LabelKanSpaces

@[expose] public section

/-! # Rectangular coverage implies preservation of every marking -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native
open Cells.Native.Recognition.Rectangular (maps single Covered)
noncomputable section
variable {n : Nat} (A : Globular n) {T : Pre (theta n)}

open Tamsamani (Hom atVertex)
open Select (part)
open Recognition.Rectangular (CoherentLabel)

abbrev unmarked (T : Pre (theta n)) :=
  asSpace (Recognition.Rectangular.maps (A.nerve .unit) T)

def allTests (k : Outer.CompleteSegal T) : Select.Test (unmarked A T) where
  holds z := Covered (single (T := A) (X := T) z)
  invariant := by
    intro x y h
    apply Recognition.Rectangular.invariant (fun _ => k)
    intro a
    cases a
    exact h

abbrev condition (T : Pre (theta n)) := Disks.rectDerived (A.marks .unit) T

theorem closed (T : Pre (theta n)) : Pasting.ComponentsOf.Closed (condition A T) :=
  (Disks.rectMarks (A.marks .unit)).coherent_closed (T.pull (Rect.rho n).toFun)

variable (k : Outer.CompleteSegal T) (t : Rect.Multi.Top T)

include t in
theorem vertex_marked (z : CoherentLabel A T) (h : (allTests A k).holds z) :
    (condition A T).has z := by
  obtain ⟨_,j,r,_⟩ := Recognition.Rectangular.lemma_8_1 A k t z h
  let M := A.marks .unit
  let a := ((Realization.project M T).thenMap (Disks.comparison M T)).app j.plain
  apply closed A T (p := a.val) _ a.property
  erw [Pasting.Simp.quotient_zero,Pasting.Simp.quotient_zero]
  exact r

include t in
theorem marked {m : Nat} (z : (unmarked A T).pt () m) (h : (part (allTests A k)).has z) :
    (condition A T).has z := by
  let a := atVertex (unmarked A T) 0 z
  apply closed A T (p := a) _ (vertex_marked A k t a h)
  erw [Pasting.Simp.quotient_zero]

include k in
theorem unmarked_kan : Fibrant (unmarked A T) :=
  Basis.kan_space (Bar.Bifunctor.kan
    (E := Ran.mapping ((A.nerve .unit).pull (Rect.rho n)) (Recognition.Rectangular.row T))
    (fun _ _ => Pasting.Functions.object (object_kan k.fibrant.injective _)))

end
end WeakUnits.Rezk.Kan.Enriched.Labels
