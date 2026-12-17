module
public import WeakUnits.CompositionWitnesses

@[expose] public section

/-! # The binary witness for composition of legal paths -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)

open Theta.Strings

noncomputable abbrev join₁ (p q : C.graph.Globe₁) (h : p.total.dst = q.total.src) : C.graph.Globe₁ :=
  Chain.single C.graph.paths (p.total.comp q.total h)

theorem join₁_val (p q : C.graph.Globe₁) (h : p.total.dst = q.total.src) :
    (C.join₁ p q h).total = p.total.comp q.total h := Chain.single_total _ _

theorem path_triangle (p q : C.graph.Globe₁) (h : p.total.dst = q.total.src) :
    Triangle (C := theta 3) C.one (theta 3).pt p q (C.join₁ p q h) := by
  let t := Chain.cons (A := C.graph.paths) p.total q h
  refine ⟨t,Chain.single_ext (Chain.cons_head (A := C.graph.paths) (p := q) h),
    Chain.single_ext rfl,Chain.single_ext ?_⟩
  exact (C.graph.multiply_eq h).trans (C.join₁_val _ _ _).symm

noncomputable def vertex₁ (p : C.graph.Globe₁) (e : Bool) : C.graph.Obj :=
  if e then p.total.dst else p.total.src

theorem path_side (p : C.graph.Globe₁) (e : Bool) :
    C.one.res (faces₁.face e) p = C.first.inc.app (x := disk₀) (C.vertex₁ p e) :=
  Ordinary.node_one (A := C.graph.paths) (p.at_end e)

theorem at_vertex (p : C.graph.Globe₁) (e : Bool) :
    C.one.res (if e then target (theta 3).pt else source (theta 3).pt) p =
      C.first.inc.app (x := disk₀) (C.vertex₁ p e) := by
  cases e
  · exact C.path_side p false
  exact C.path_side p true

end WeakUnits.Rewriting.Computad
