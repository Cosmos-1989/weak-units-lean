module
public import WeakUnits.SingleComparison
public import WeakUnits.CellwiseRepresentation

@[expose] public section

/-! # All five component relations for an arbitrary pure comparison -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

namespace SingleIndex

/-- A complete model of the target has a strict representative.
Composing with its comparison gives one reference chart on Z. -/
theorem reference {X : Pre (theta 4)} (u : Presents X Z) (k : Outer.CompleteSegal X)
    (z : Rect.Multi.Top X) : ∃ s : Chart Z, FourNerve.Recursive s.obj ∧ Recognizes s.label := by
  obtain ⟨B,r,p,_,e,_⟩ := Cells.Algebraic.represent X ⟨k,z⟩
  let y : Presents (FourNerve.real B.val) Z :=
    ⟨u.fibrant,(CompleteDiagram.pureMap p).thenMap u.compare,
      fun t => (e t.val).comp (u.equivalence t)⟩
  exact ⟨⟨B.val,canonicalLabel y,canonical_comparison r y⟩,r,canonical_recognition r y⟩

end SingleIndex

namespace ComponentComparison
variable {X : Pre (theta 4)} (c : ComponentComparison v) (u : Presents X Z)
    (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
include c u k z

/-- The comparison tests imply reflection and preservation in every
degree. No weak unit of the source has to be given in advance. -/
theorem recognizes : Recognizes v := by
  obtain ⟨s,_,d⟩ := SingleIndex.reference u k z
  exact SingleIndex.transport u k z ⟨A,v,c⟩ s d

/-- The fibres of the maps to component sets are precisely the
recursive equivalence classes. In top degree they are singletons. -/
theorem relations :
    (∀ x y, StrictMap.rel0 A x y ↔ objectClass v x = objectClass v y) ∧
    (∀ w x y, A.rel1 w x y ↔ at₁.componentOf (Presents.lower₁ Z) (lab₁ v) w x =
      at₁.componentOf (Presents.lower₁ Z) (lab₁ v) w y) ∧
    (∀ w x y, A.rel2 w x y ↔ at₂.componentOf (Presents.lower₂ Z) (lab₂ v) w x =
      at₂.componentOf (Presents.lower₂ Z) (lab₂ v) w y) ∧
    (∀ w x y, A.rel3 w x y ↔ at₃.componentOf (Presents.lower₃ Z) (lab₃ v) w x =
      at₃.componentOf (Presents.lower₃ Z) (lab₃ v) w y) ∧
    (∀ w x y, x = y ↔ at₄.componentOf Z v w x = at₄.componentOf Z v w y) := by
  have h := c.recognizes u k z
  exact ⟨h.objects,fun w x y => (h.one w x y).trans (at₁.linked_iff _ _ _ _ _),
    fun w x y => (h.two w x y).trans (at₂.linked_iff _ _ _ _ _),
    fun w x y => (h.three w x y).trans (at₃.linked_iff _ _ _ _ _),
    fun w _ _ => ⟨congrArg _,fun e => c.four_injective w e⟩⟩

end ComponentComparison

end
end WeakUnits.Theta.Indexed
