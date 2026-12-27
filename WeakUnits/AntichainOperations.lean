module
public import WeakUnits.AntichainNerve

@[expose] public section

/-! # Both directed products, boundaries and letters on the discrete part -/

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary Incidence Cube Axis Construction

variable {P : Rules} {Z : Three P} (C : Computad Z)
noncomputable section

variable {C}

theorem barBoundary (p : C.barPlane.Globe₂) (e : Bool) :
    (C.barPlane.edge₂ p e).total =
      if e then C.output (C.src ⟨(decodeBar p).top,(decodeBar p).walk⟩)
      else C.input (C.src ⟨(decodeBar p).top,(decodeBar p).walk⟩) := by
  rw [edge₂_val]
  cases e
  · refine Arrow.ext rfl rfl ?_
    change p.principal.val.src = (raiseArrow p.principal.val).val.src.src
    rw [raise_src,Fill.src_act]
  · refine Arrow.ext rfl rfl ?_
    change p.principal.val.dst = (raiseArrow p.principal.val).val.src.dst
    rw [raise_src,Fill.dst_act]

theorem decode_across {p q : C.barPlane.Globe₂} (e : p.dst = q.src) :
    (decodeBar (C.barPlane.across p q)).start = (decodeBar p).start ∧
    (decodeBar (C.barPlane.across p q)).stop = (decodeBar q).stop ∧
    (decodeBar (C.barPlane.across p q)).top =
      horizontal.lower (decodeBar p).top (decodeBar q).top := by
  refine ⟨C.barPlane.across_start e,C.barPlane.across_stop e,?_⟩
  change (raiseArrow (C.barPlane.across p q).principal.val).val = _
  rw [C.barPlane.across_value e]
  exact raise_prod (Z := Z) (x := p.principal.val) (y := q.principal.val) (d := horizontal) trivial

theorem bar_match (p q : C.barPlane.Globe₂) :
    p.principal.val.dst = q.principal.val.src ↔
      vertical.Fits (decodeBar p).top.src (decodeBar q).top.src := by
  change _ ↔ (raiseArrow p.principal.val).val.src.dst = (raiseArrow q.principal.val).val.src.src
  rw [raise_src,raise_src,Fill.src_act,Fill.dst_act]

theorem decode_along {p q : C.barPlane.Globe₂} (e : p.principal.val.dst = q.principal.val.src) :
    (decodeBar (C.barPlane.along p q e)).start = (decodeBar p).start ∧
    (decodeBar (C.barPlane.along p q e)).stop = (decodeBar p).stop ∧
    (decodeBar (C.barPlane.along p q e)).top =
      vertical.lower (decodeBar p).top (decodeBar q).top := by
  refine ⟨rfl,rfl,?_⟩
  change (raiseArrow (C.barPlane.along p q e).principal.val).val = _
  rw [C.barPlane.along_value e]
  exact raise_prod (Z := Z) (x := p.principal.val) (y := q.principal.val) (d := vertical) e

theorem decode_old (C : Computad Z) (b : P.Box) :
    (decodeBar (C.barPlane.letter₂ (.inr b))).top = Cell3.id (Cell.box P b) := by
  change (raiseArrow (C.barPlane.letter₂ _).principal.val).val = _
  rw [letter₂_val,← raise_old Z,Fill.box]
  rfl

theorem decode_new (C : Computad Z) (z : Z.shape.Box) :
    (decodeBar (C.barPlane.letter₂ (.inl z))).top = Cell3.single (atom Z z) := by
  change (raiseArrow (C.barPlane.letter₂ _).principal.val).val = _
  rw [letter₂_val]
  exact raise_new Z z

end
end WeakUnits.Rewriting.Computad
