module
public import Geometry.LiftedTracks
public import WeakUnits.PullbackLoops

@[expose] public section

/-! # Transport on every edge and on zigzags in pullbacks -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} [Group G] {m n k : ℕ}

open Pasting
open Theta.Strings (endpoints arrow_ext)
open scoped unitInterval

variable {X Y Z : Pasting.Simp}

open Pasting.Arc (atEnd)
variable {T : Type} {p : Pasting.Map X Y} {f : Pasting.Map Z Y}

def segment (s : Z.obj 1) : Path (vertex Z (atEnd s 0)) (vertex Z (atEnd s 1)) where
  toFun t := atSimplex Z s (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by rw [StdSimplex.homeomorphI_symm_zero,end_vertex]; rfl
  target' := by rw [StdSimplex.homeomorphI_symm_one,end_vertex]; rfl

namespace Cocycle
variable (d : Cocycle Y G)

def arc (u : Y.obj 1) : Path (mark (1 : G)) (mark (d.edge u)) where
  toFun t := chart (d.potentials u) (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by rw [StdSimplex.homeomorphI_symm_zero,chart_vertex,d.initial]
  target' := by
    rw [StdSimplex.homeomorphI_symm_one,chart_vertex]
    exact congrArg (mark ∘ d.edge) (side_one u)

theorem along (f : Pasting.Map Z Y) (s : Z.obj 1) :
    Carries (d.detector.comp (realize f).hom)
      (vertex Z (atEnd s 0)) (vertex Z (atEnd s 1)) (d.edge (f.app s)) := by
  refine ⟨segment s,d.arc (f.app s),fun t => ?_⟩
  let q := StdSimplex.homeomorphI.symm t
  change proj (chart (d.potentials (f.app s)) q) = d.detector (realize f (atSimplex Z s q))
  rw [atSimplex_map,d.formula]

end Cocycle

/-- The chosen coordinates take parallel transport back towards the
starting fibre. Multiplication is in order of traversal. -/
theorem zigzag (d : Cocycle Y (Equiv.Perm T)) (label : X.obj 0 → T)
    (step : ∀ u : X.obj 1, label (atEnd u 0) = d.edge (p.app u) (label (atEnd u 1)))
    {x y : (Fork.obj p f).obj 0} (h : Components.Path (Fork.obj p f).edges x y) :
    ∃ g : Equiv.Perm T,
      Carries (d.detector.comp (realize f).hom) (vertex Z x.snd) (vertex Z y.snd) g ∧
      label x.fst = g (label y.fst) := by
  induction h with
  | step e =>
    obtain ⟨s,rfl,rfl⟩ := e
    refine ⟨_,d.along f s.snd,?_⟩
    have a := step s.fst
    rw [s.meet] at a
    exact a
  | rev _ ih =>
    obtain ⟨g,c,r⟩ := ih
    exact ⟨_,c.reverse,by rw [r]; exact (g.symm_apply_apply _).symm⟩
  | concat _ _ ih jh =>
    obtain ⟨g,c,r⟩ := ih
    obtain ⟨h,b,s⟩ := jh
    exact ⟨_,c.trans b,by rw [r,s]; rfl⟩

end Holonomy

end
end WeakUnits.Geometry
