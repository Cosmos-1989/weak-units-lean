module
public import WeakUnits.DiagramTransformations

@[expose] public section

/-! # One strict refinement for an entire family of diagrams -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {A B : RelFun J (category I C)}

def ofChange (t : Change A B) : Arrow A B where
  app x := t.val x
  natural f := t.natural f

def uncurryChange (t : Change A B) : Change (uncurry A) (uncurry B) where
  val := (flatten (ofChange t)).app
  weak x := t.weak x.1 x.2
  natural f := (flatten (ofChange t)).natural f

theorem uncurryZigzag (h : Zigzag A B) : Zigzag (uncurry A) (uncurry B) := by
  induction h with
  | step t => exact .step (uncurryChange t)
  | refl => exact .refl _
  | rev _ a => exact .rev a
  | join _ _ a b => exact .join a b

theorem uncurrySpan (h : DiagramSpan A B) : DiagramSpan (uncurry A) (uncurry B) := by
  obtain ⟨M,⟨a⟩,⟨b⟩⟩ := h
  exact ⟨uncurry M,⟨uncurryChange a⟩,⟨uncurryChange b⟩⟩

theorem zigzag_iff : Zigzag A B ↔ Zigzag (uncurry A) (uncurry B) := by
  refine ⟨uncurryZigzag, fun h => ?_⟩
  have k := curryZigzag h
  rw [curry_uncurry,curry_uncurry] at k
  exact k

theorem span_iff : DiagramSpan A B ↔ DiagramSpan (uncurry A) (uncurry B) := by
  refine ⟨uncurrySpan, fun h => ?_⟩
  have k := currySpan h
  rw [curry_uncurry,curry_uncurry] at k
  exact k

/-- Strict common refinements are stable under passage to a relative
diagram category, with arbitrary markings on either small index. -/
theorem refinement (I : Relative.{0,0}) (h : SingleRefinement C) :
    SingleRefinement (category I C) :=
  fun z => span_iff.mpr (h (uncurryZigzag z))

theorem on_diagrams {F : RelFun C C} (I : Relative.{0,0}) (h : OnDiagrams F) :
    OnDiagrams (post I F) := by
  intro J A
  apply zigzag_iff.mpr
  rw [uncurry_post]
  exact h _ _

end
end WeakUnits.Ordinary.Diagrams
