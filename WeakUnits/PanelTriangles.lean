module
public import WeakUnits.PanelSubstitution

@[expose] public section

/-! # Binary triangles in the two-dimensional nerve before extension to the common site -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

theorem row_triangle {p q : C.Globe₂} (e : p.dst = q.src) :
    Triangle (C := theta 1) C.nerve₂ inner₁ p q (C.across p q) := by
  obtain ⟨t,u,v,w⟩ := C.across_triangle e
  have h (s) : C.nerve₂.res (leg (C := theta 1) inner₁ s) t =
      C.two.res (leg (C := theta 3) up₁ s) t :=
    congrArg (fun f => C.nerve₂.res f t) (leg_low s).symm
  exact ⟨t,(h .fst).trans u,(h .snd).trans v,(h .out).trans w⟩

theorem stack_triangle {p q : C.Globe₂} (e : p.principal.val.dst = q.principal.val.src)
    (l : p.src = q.src) :
    Triangle (C := base) (homs (C := theta 1) C.nerve₂) () p q (C.along p q e) := by
  obtain ⟨t,u,v,w⟩ := C.along_triangle e l
  have h (s) : C.nerve₂.res (up (C := theta 1) (leg (C := base) () s)) t =
      C.two.res (up (C := theta 3) (leg (C := theta 2) (theta 2).pt s)) t :=
    congrArg (fun f => C.nerve₂.res f t) (step_low s).symm
  exact ⟨t,(h .fst).trans u,(h .snd).trans v,(h .out).trans w⟩

theorem along_meets {p q : C.Globe₂} (e : p.principal.val.dst = q.principal.val.src)
    (l : p.src = q.src) : C.edge₂ p true = C.edge₂ q false := by
  have v : C.graph.Walk p.src p.principal.val.dst p.dst := (C.output p.principal).walk
  rw [e,l] at v
  apply Chain.single_ext
  rw [C.edge₂_val,C.edge₂_val]
  exact Incidence.Arrow.ext l (v.dst_eq q.principal.property) e

namespace Map₂
variable (m : Map₂ C D) {p q : C.Globe₂}

theorem across (e : p.dst = q.src) :
    m.grid (C.across p q) = D.across (m.grid p) (m.grid q) :=
  ((row_triangle e).map m.panel).unique
    (row_triangle ((m.target _).trans ((congrArg _ e).trans (m.source _).symm)))
      (spine (S := Support.thetaSystem 1) D.strict₂)

theorem meeting (e : p.principal.val.dst = q.principal.val.src) (l : p.src = q.src) :
    (m.grid p).principal.val.dst = (m.grid q).principal.val.src := by
  have z := congrArg (fun z : D.graph.Globe₁ => z.total.word)
    ((m.edge₂ _ true).trans ((congrArg m.word (along_meets e l)).trans (m.edge₂ _ false).symm))
  rw [D.edge₂_word,D.edge₂_word] at z
  exact z

theorem along (e : p.principal.val.dst = q.principal.val.src) (l : p.src = q.src) :
    m.grid (C.along p q e) = D.along (m.grid p) (m.grid q) (m.meeting e l) :=
  ((stack_triangle e l).map (m.panel.pull (suspension (theta 1)))).unique
    (stack_triangle (m.meeting e l) ((m.source _).trans ((congrArg _ l).trans (m.source _).symm)))
      (spine (S := Support.thetaSystem 0) (hom_strict (theta_constant 1) D.strict₂))
end Map₂
end
end WeakUnits.Rewriting.Computad
