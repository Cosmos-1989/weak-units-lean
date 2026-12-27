module
public import WeakUnits.AntichainNerve
public import WeakUnits.ReadHorizontalFactors

@[expose] public section

/-! # The one-dimensional skeleton and exterior words of marked generators -/

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary Incidence Cube Axis Construction

variable {P : Rules} {Z : Three P} (C : Computad Z)
noncomputable section

/-- The inclusion of the one-skeleton supplies the genuine identity, with
its original vertex retained even when the lower word is empty. -/
theorem decode_identity (v : C.graph.Globe₁) :
    let p : C.barPlane.Globe₂ := C.barPlane.second.inc.app (x := disk₂) v
    (decodeBar p).start = v.total.src ∧ (decodeBar p).stop = v.total.dst ∧
      (decodeBar p).top = Cell3.id (Cell.id v.total.word) := by
  intro p
  have h : C.barPlane.second.inc.app (x := disk₂) v = p := rfl
  have a : p.chain = v := C.barPlane.second.start.right (x := disk₂) v
  have k := (HorizontalScreen.plane_old p).mp ⟨_,h⟩
  have m := (Cell.zero_iff _).mp k
  rw [← HorizontalScreen.plane_word h] at m
  refine ⟨congrArg (fun r : C.barPlane.graph.Globe₁ => r.total.src) a,
    congrArg (fun r : C.barPlane.graph.Globe₁ => r.total.dst) a,?_⟩
  change (raiseArrow p.principal.val).val = _
  rw [m,← Axis.old_id Z,raise_old]
  rfl

theorem old_word (b : P.Box) (e : Bool) :
    (C.barPlane.box_end (.inr b) e).total.word = (C.box_end b e).total.word := by
  rw [C.barPlane.box_words,C.box_words]
  rfl

theorem new_word (z : Z.shape.Box) (e : Bool) :
    (C.barPlane.box_end (.inl z) e).total.word =
      if e then Z.shape.output z else Z.shape.input z := by
  rw [C.barPlane.box_words]
  rfl

end
end WeakUnits.Rewriting.Computad
