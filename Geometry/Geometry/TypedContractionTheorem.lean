module
public import Geometry.OccurrenceContraction

@[expose] public section

/-! # Substitution in the computad tested on the event poset of its subdivision -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

open Rewriting.NamedRegions
variable (p : C.Two x y) {A : Signature P.Edge}
  (S : A.Box → (drawing p.val).Event → Prop)

theorem simultaneous (F : Fill A P.sig) (h : F.Complete) :
    (∃ s : Based C.graph x y A, Realizes S F s.raw ∧ Based.fill C s F = p ∧
      (∀ H : Fill A P.sig, C.input (Based.fill C s H) = C.input p ∧
        C.output (Based.fill C s H) = C.output p) ∧
      ∀ t : Based C.graph x y A, Realizes S F t.raw → t = s) ↔
    (∀ r, Nonempty (Rewriting.Occurrence (drawing p.val) (F.insert r) (S r))) ∧
      NamedRegions.Disjoint S ∧ ∀ i, ¬ Relation.TransGen (between p S) i i := by
  rw [substitution (C := C) (a := p) (drawn p.val) h]
  exact and_congr_right' (and_congr_right' (forall_congr' fun i => not_congr (reach p S i i).symm))

end
end WeakUnits.Geometry.Occurrence.Plane
