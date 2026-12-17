module
public import WeakUnits.VerticalDiagram

@[expose] public section

/-! # Three restrictions of the two-storey globe diagram -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)
open Theta.Strings Theta.Collapse.Wreath

variable {p q : C.Globe₂} (h : p.principal.val.dst = q.principal.val.src)

theorem grid_first : C.onGrid (C.compositeGrid p q h) .fst = p := by
  refine Based.same ?_ 0 (Nat.zero_le _) rfl
  refine Stack.Label.globe_ext ?_
  change (C.onGrid (C.compositeGrid p q h) _).principal.val = _
  rw [C.grid_value]
  exact Chain.cons_head (A := (free P).vertical) (a := p.principal.val)
    (p := (C.horizontalArrow q).val.1)
    (h.trans (congrArg Cell.src (C.horizontal_total _).symm))

theorem grid_second (e : p.src = q.src) : C.onGrid (C.compositeGrid p q h) .snd = q := by
  refine Based.same ?_ 0 (Nat.zero_le _) e
  refine Stack.Label.globe_ext ?_
  change (C.onGrid (C.compositeGrid p q h) _).principal.val = _
  rw [C.grid_value]
  exact C.horizontal_total q

theorem along_triangle (e : p.src = q.src) :
    Triangle (C := theta 2) (homs (C := theta 3) C.two) (theta 2).pt p q (C.along p q h) :=
  ⟨C.compositeGrid p q h,C.grid_first h,C.grid_second h e,rfl⟩

theorem along_value :
    (C.along p q h).principal.val = p.principal.val.seq q.principal.val :=
  (C.grid_value _ .out).trans (congrArg (Cell.seq p.principal.val) (C.horizontal_total q))

theorem across_edges (e : p.dst = q.src) (s) :
    (C.edge₂ (C.across p q) s).total.word =
    (C.edge₂ p s).total.word ++ (C.edge₂ q s).total.word := by
  rw [edge₂_word,C.across_value e,edge₂_word,edge₂_word]
  cases s
  · exact Cell.src_tensor _ _
  exact Cell.dst_tensor _ _

theorem along_edges (e : p.src = q.src) :
    C.edge₂ (C.along p q h) false = C.edge₂ p false ∧
    C.edge₂ (C.along p q h) true = C.edge₂ q true := by
  have same := (C.along_value h)
  constructor
  · apply Chain.single_ext
    rw [C.edge₂_val,C.edge₂_val]
    exact Incidence.Arrow.ext rfl rfl ((congrArg Cell.src same).trans (Cell.src_seq h))
  apply Chain.single_ext
  have k : p.dst = q.dst := by
    have y := (C.output p.principal).walk
    have v : C.graph.Walk p.src p.principal.val.dst p.dst := y
    rw [h,e] at v
    exact v.dst_eq q.principal.property
  rw [C.edge₂_val,C.edge₂_val]
  exact Incidence.Arrow.ext e k ((congrArg Cell.dst same).trans (Cell.dst_seq h))

end WeakUnits.Rewriting.Computad
