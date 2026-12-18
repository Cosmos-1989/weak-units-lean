module
public import WeakUnits.SuccessiveSubstitutions
public import WeakUnits.VerticalValue

@[expose] public section

/-! # Maps of typed graphs act on the labelled path nerves -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

structure Map₁ (C : Computad Z) (D : Computad Z') where
  obj : C.graph.Obj → D.graph.Obj
  edge : P.Edge → P'.Edge
  path : NatMap C.graph.nerve₁ D.graph.nerve₁
  subst : C.pathStep.Subst D.pathStep (discreteMap _ obj) edge path

namespace Map₁
variable (m : Map₁ C D)

def one : NatMap C.one D.one :=
  ((m.path.pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem first : C.first.Subst D.first (discreteMap _ m.obj) m.edge m.one :=
  m.subst.raise.raise.raise

theorem pulls : Pulls m.path :=
  C.pathGeometry.pulls D.pathGeometry m.subst (pulls_discrete _)

def word (p : C.graph.Globe₁) : D.graph.Globe₁ := m.one.app (x := disk₁) p

theorem vertex (p : C.graph.Globe₁) (e : Bool) :
    D.vertex₁ (m.word p) e = m.obj (C.vertex₁ p e) := by
  apply D.first.inc_inj (x := disk₀)
  exact (D.path_side _ e).symm.trans (((m.one.natural _ _).symm).trans
    ((congrArg m.one.app (C.path_side p e)).trans (m.first.lower_map _)))

theorem src (p : C.graph.Globe₁) : (m.word p).total.src = m.obj p.total.src := m.vertex p false
theorem dst (p : C.graph.Globe₁) : (m.word p).total.dst = m.obj p.total.dst := m.vertex p true

theorem nonempty (p : C.graph.Globe₁) (e : p.total.word ≠ []) :
    (m.word p).total.word ≠ [] := by
  intro h
  apply e
  have k := C.pathGeometry.detects_old D.pathGeometry m.subst (pulls_discrete _)
    (x := (topGlobe 1).obj) p
  exact List.length_eq_zero_iff.mp (k.mp (List.length_eq_zero_iff.mpr h))

def ofEdges (o : C.graph.Obj → D.graph.Obj) (e : P.Edge → P'.Edge)
    (a : ∀ i t, o (C.first.side faces₁ i t) = D.first.side faces₁ (e i) t) : Map₁ C D :=
  let k := (C.pathStep.free D.pathGeometry.strict).raise.raise.raise
  let q := substitute (s := C.first) (s' := D.first) k (discreteMap _ o) e (d := faces₁) a
  ⟨o,e,_,Subst.down (Subst.down (Subst.down q.choose_spec))⟩
end Map₁
end
end WeakUnits.Rewriting.Computad
