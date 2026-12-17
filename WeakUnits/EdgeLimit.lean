module
public import WeakUnits.EdgeIntervals

@[expose] public section

/-! # Descent of relative homotopy limits to the one-column intervals -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

variable {Z : Simp} {G : Bar.Diagram (Slice.cat F (S.slot j))}
    (A : G.Base Z)

def edges : Pasting.Over.Hom (A.reindex (takeEdge F j)).limit A.limit :=
  (A.reindex (takeEdge F j)).restrict (putEdge F j)

theorem reinstate :
    (A.reindex (takeEdge F j)).change (shrink F j) =
      Pasting.Over.ident (A.reindex (takeEdge F j)).limit := by
  apply Pasting.Over.Hom.ext
  intro n t
  exact Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun p v =>
    G.unit (a := (takeEdge F j).obj p.first) (t.cone.val p v))

theorem recover_edge : Pasting.Over.Equiv (edges A) := by
  refine ⟨A.restrict (takeEdge F j),?_,.refl _⟩
  exact (Pasting.Over.Zigzag.step
      ((A.reindex (takeEdge F j)).homotopy (shrink F j))).trans
    (.of_eq (reinstate A))

theorem corner : Pasting.Over.Equiv (A.restrict (takeEdge F j)) := by
  exact ⟨edges A,.refl _,(Pasting.Over.Zigzag.step
      ((A.reindex (takeEdge F j)).homotopy (shrink F j))).trans (.of_eq (reinstate A))⟩

end
end Rect
end Positive
end WeakUnits.Theta
