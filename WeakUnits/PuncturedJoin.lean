module
public import WeakUnits.PuncturedDiagram

@[expose] public section

/-! # The canonical map from a punctured diagram to the join -/
namespace WeakUnits.Join.Diagram
open CutMaps
open Pasting (Simp HEquiv KanTest TrivialFibration)
variable {A B : Thin} (D : Diagram A B)

open Nerves

def totalIso : OrderIso D.total D.groth where
  to
    | .inl x => ⟨.root x,trivial⟩
    | .inr ⟨b,y⟩ => ⟨.slot b y,trivial⟩
  reflect := by
    rintro (x|⟨b,y⟩) (t|⟨c,z⟩) <;> exact Iff.rfl
  inj := by
    rintro (x|⟨b,y⟩) (t|⟨c,z⟩) e <;> cases e <;> rfl
  onto := by
    rintro ⟨x,h⟩
    cases x with
    | root x => exact ⟨.inl x,rfl⟩
    | slot b y => exact ⟨.inr ⟨b,y⟩,rfl⟩
    | cap _ => exact False.elim h

theorem via_total : D.forget = thenMap D.totalIso.forward D.collapse := by
  apply map_eq
  rintro (x|⟨y,z⟩) <;> rfl

theorem total_test (b : FiniteOrder B) : KanTest (map D.forget) := by
  rw [D.via_total]
  exact KanTest.comp (KanTest.of_equiv (iso_equiv D.totalIso)) (D.collapse_test b)

/-- No nonemptiness assumption on A or B and no requirement that
the transitions preserve the least elements. The test uses the
simplicial mapping spaces into every Kan complex. -/
theorem join_test (b : FiniteOrder B) (K : Simp)
    (h : ∀ i, TrivialFibration (Pasting.PathObject.ev K i)) :
    HEquiv (Pasting.Functions.pre (map D.forget) K) :=
  D.total_test b (Pasting.PathObject.of_lifts h)

end WeakUnits.Join.Diagram
