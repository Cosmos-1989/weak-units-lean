module
public import WeakUnits.HorizontalDiagram

@[expose] public section

/-! # Vertical pasting with the two outer vertices retained -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)
open Theta.Strings Theta.Collapse.Wreath

noncomputable abbrev middle := rep (C := theta 2) (theta 2).pt 2
noncomputable abbrev middle₂ := susp (C := theta 1) (OrdinalShape.std 2)

theorem step_low (s : Side) :
    (Reduction.top 2).r.map ((Reduction.top 3).r.map
      (up (C := theta 3) (leg (C := theta 2) (theta 2).pt s))) =
      up (C := theta 1) (leg (C := base) () s) := by
  cases s <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => rfl))

noncomputable def stackOf (p q : C.Globe₂) (h : p.principal.val.dst = q.principal.val.src) :
    Chain (free P).vertical 2 :=
  Chain.cons p.principal.val (C.horizontalArrow q).val.1
    (h.trans (congrArg Cell.src (C.horizontal_total _).symm))

noncomputable def compositeGrid (p q : C.Globe₂)
    (h : p.principal.val.dst = q.principal.val.src) : C.Face₂ middle₂ where
  data := @arrowPanel (theta 1) (OrdinalShape.std 2) (free P).plane (C.stackOf p q h)
  vertex := p.vertex
  legal i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change C.graph.Walk p.src (Cell.src (C.stackOf p q h).total) p.dst
    have e : (C.stackOf p q h).total =
        p.principal.val.seq (C.horizontalArrow q).val.1.total := rfl
    rw [e,Cell.src_seq (h.trans (congrArg Cell.src (C.horizontal_total _).symm))]
    exact p.principal.property

noncomputable def onGrid (t : C.Face₂ middle₂) (s : Side) : C.Globe₂ :=
  C.two.res (x := disk₂) (y := susp (C := theta 3) middle)
    (up (C := theta 3) (leg (C := theta 2) (theta 2).pt s)) t

theorem grid_value (t : C.Face₂ middle₂) (s : Side) :
    (C.onGrid t s).principal.val = ((t.panel.string (0 : Fin 1)).res
      (Hom.outer (leg (C := base) () s))).total := by
  have h : C.onGrid t s = C.nerve₂.res (up (C := theta 1) (leg (C := base) () s)) t :=
    congrArg (fun f => C.nerve₂.res f t) (step_low s)
  refine ((C.onGrid t s).panel.base_edge (0 : Fin 1)).trans ?_
  rw [h]
  exact congrArg (fun p : Chain (free P).vertical 1 => p.total)
    (at_up (x := inner₁) (y := OrdinalShape.std 2) (free P).plane t.panel (leg (C := base) () s))

theorem grid_start (t : C.Face₂ middle₂) (s : Side) : (C.onGrid t s).src = t.src := rfl
theorem grid_stop (t : C.Face₂ middle₂) (s : Side) : (C.onGrid t s).dst = t.dst := rfl

noncomputable def along (p q : C.Globe₂) (h : p.principal.val.dst = q.principal.val.src) :=
  C.onGrid (C.compositeGrid p q h) .out

end WeakUnits.Rewriting.Computad
