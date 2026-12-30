module
public import WeakUnits.FibreSpanLaws

@[expose] public section

/-! # Nerve invariance of a based coherent limit with acyclic terms -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {I J L : Category.{0,0}} {Z : Simp} {P : Diagram J}
    (A : Base P Z) (s : P.limit.obj 0) (F : Fun I J)

variable (a : ∀ j, Acyclic (P.obj j)) (k : ∀ j, KanFibration (A.proj j))
include a k

theorem span_maps :
    TrivialFibration (A.toSection s) ∧ TrivialFibration (A.toObstruction s) :=
  ⟨TrivialFibration.seq (forgetPath_trivial s _ _ (limit_acyclic a))
    A.functionPullback.symm.trivial,
    sendPath_trivial _ _ _ (A.readCone_kan k)⟩

theorem bridge_equiv (h : HEquiv (induced F)) (z : KanObject Z) :
    HEquiv (A.onBridge s F) := by
  refine HEquiv.cancel_right
    (.of_trivial (A.restricted_span s F a k).2.1) ?_
  rw [natural_obstruction]
  exact (HEquiv.of_trivial (A.span_maps s a k).2).comp (A.obstruction_equiv s F h z)

theorem based_restriction_equiv (h : HEquiv (induced F)) (z : KanObject Z) :
    HEquiv (A.restrict F).map := by
  obtain ⟨t⟩ := Acyclic.point (limit_acyclic a)
  refine HEquiv.cancel_left (.of_trivial (A.span_maps t a k).1) ?_
  rw [← natural_section]
  exact (A.bridge_equiv t F a k h z).comp (.of_trivial (A.restricted_span t F a k).1)

end WeakUnits.Bar.Diagram.Base
