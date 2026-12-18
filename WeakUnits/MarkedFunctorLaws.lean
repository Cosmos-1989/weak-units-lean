module
public import WeakUnits.MarkedTransfer

@[expose] public section

/-! # Realization and bridge realization of a unit-preserving substitution -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

open Realization
variable (e : StrictMap.Unital p.strict) (b : StrictMap.Unital q.strict)

def realized (e : StrictMap.Unital p.strict) := send (p.marked e)
def auxiliary (e : StrictMap.Unital p.strict) := send (p.intermediate e)

theorem realized_id {r : Morphism U U} (h : r = id U) (k : StrictMap.Unital r.strict) :
    r.realized k = Transform.id U.realization :=
  (congrArg send (show r.marked k = Marking.Hom.unit U.marks from
    Marking.Hom.ext ((congrArg positive h).trans (positive_id _)))).trans (send_unit _)

theorem auxiliary_id {r : Morphism U U} (h : r = id U) (k : StrictMap.Unital r.strict) :
    r.auxiliary k = Transform.id (Realization.realize U.bridgeMarks) :=
  (congrArg send (show r.intermediate k = Marking.Hom.unit U.bridgeMarks from
    Marking.Hom.ext ((congrArg between h).trans (between_id _)))).trans (send_unit _)

theorem realized_seq {r : Morphism U W} (h : r = p.seq q) (k : StrictMap.Unital r.strict) :
    r.realized k = (p.realized e).thenMap (q.realized b) :=
  (congrArg send (show r.marked k = (p.marked e).seq (q.marked b) from
    Marking.Hom.ext ((congrArg positive h).trans (p.positive_seq q)))).trans (send_comp _ _)

theorem auxiliary_seq {r : Morphism U W} (h : r = p.seq q) (k : StrictMap.Unital r.strict) :
    r.auxiliary k = (p.auxiliary e).thenMap (q.auxiliary b) :=
  (congrArg send (show r.intermediate k = (p.intermediate e).seq (q.intermediate b) from
    Marking.Hom.ext ((congrArg between h).trans (p.between_seq q)))).trans (send_comp _ _)

theorem auxiliary_equiv (c : Outer.Rezk X) (d : Outer.Rezk Y) (h : Pointwise p.target) :
    Pointwise (p.auxiliary e) := by
  have l := (Lambda.detects p.target).mp h.local
  have w := (U.zigzag_equivalence c).2.1.local.comp l.local
  rw [← p.second_natural e c d] at w
  exact (Local.cancel_right (V.zigzag_equivalence d).2.1.local w).pointwise
    (complete _) (complete _)

theorem realized_equiv (c : Outer.Rezk X) (d : Outer.Rezk Y) (h : Pointwise p.target) :
    Pointwise (p.realized e) := by
  have w := (p.auxiliary_equiv e c d h).local.comp V.first_pointwise.local
  unfold auxiliary at w
  rw [p.first_natural e] at w
  exact (Local.cancel_left U.first_pointwise.local w).pointwise (complete _) (complete _)
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
