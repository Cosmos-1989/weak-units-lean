module
public import WeakUnits.WordSubstitution

@[expose] public section

/-! # Maps of planar signatures preserve both path faces and their endpoints -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

structure Map₂ (C : Computad Z) (D : Computad Z') extends Map₁ C D where
  box : P.Box → P'.Box
  panel : NatMap C.nerve₂ D.nerve₂
  boxes : C.planeStep.Subst D.planeStep (path.pull (Reduction.top 1).r) box panel

namespace Map₂
variable (m : Map₂ C D)

def two : NatMap C.two D.two := (m.panel.pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem second : C.second.Subst D.second m.one m.box m.two := m.boxes.raise.raise

theorem pulls : Pulls m.panel :=
  C.planeGeometry.pulls D.planeGeometry m.boxes (Pulls.up m.toMap₁.pulls)

def grid (p : C.Globe₂) : D.Globe₂ := m.two.app (x := disk₂) p

theorem edge₂ (p : C.Globe₂) (e : Bool) :
    D.edge₂ (m.grid p) e = m.word (C.edge₂ p e) := by
  apply D.second.inc_inj (x := disk₁)
  exact (D.diagram_side _ e).symm.trans ((m.two.natural _ _).symm.trans
    ((congrArg m.two.app (C.diagram_side p e)).trans (m.second.lower_map _)))

theorem source (p : C.Globe₂) : (m.grid p).src = m.obj p.src :=
  (congrArg (fun t : D.graph.Globe₁ => t.total.src) (m.edge₂ p false)).trans
    (m.toMap₁.src _)

theorem target (p : C.Globe₂) : (m.grid p).dst = m.obj p.dst :=
  (congrArg (fun t : D.graph.Globe₁ => t.total.dst) (m.edge₂ p false)).trans
    (m.toMap₁.dst _)

theorem letter (i : P.Box) : m.grid (C.letter₂ i) = D.letter₂ (m.box i) :=
  (congrArg m.grid (C.box_generator i).symm).trans
    ((m.second.top _).trans (D.box_generator _))

def ofBoxes (k : Map₁ C D) (e : P.Box → P'.Box)
    (a : ∀ i t, k.word (C.box_end i t) = D.box_end (e i) t) : Map₂ C D :=
  let g := (C.planeStep.free D.planeGeometry.strict).raise.raise
  let q := substitute (s := C.second) (s' := D.second) g k.one e (d := faces₂) a
  ⟨k,e,_,Subst.down (Subst.down q.choose_spec)⟩
end Map₂
end
end WeakUnits.Rewriting.Computad
