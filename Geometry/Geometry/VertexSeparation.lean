module
public import Geometry.ContinuousEdgeLift

@[expose] public section

/-! # Every vertex labelling extends to a continuous profile on geometric realization -/
namespace WeakUnits.Geometry.VertexLabels
open CategoryTheory Opposite SSet Convexity Holonomy
open scoped Simplicial
open Pasting
noncomputable section
variable {X : Pasting.Simp} {m n : ℕ} {T : Type} (d : X.obj 0 → T)

def colours (s : X.obj n) (i : Fin (n+1)) := d (X.act (Arrow.pick i) s)

theorem pull (s : X.obj n) (a : Arrow m n) (w : Point m) :
    chart (colours d s) (StdSimplex.map (simplexHom a) w) =
      chart (colours d (X.act a s)) w := by
  rw [chart_map]
  refine congrArg (fun l => chart l w) (funext fun i => ?_)
  exact congrArg d (X.comp (Arrow.pick i) a s).symm

def labels : Pasting.Map X (singular (TopCat.of (Profile T))) where
  app s := ((TopCat.of (Profile T)).toSSetObjEquiv _).symm (chart (colours d s))
  natural a s := by
    apply ((TopCat.of (Profile T)).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro w
    exact (pull d s a w).symm

def extend := (adj _ _ (labels d)).hom

theorem recover (x : X.obj 0) : extend d (vertex X x) = mark (d x) := by
  have r : extend d (vertex X x) = chart (colours d x) (StdSimplex.single 0) :=
    atSimplex_adj (labels d) x _
  rw [r,chart_vertex,colours,Arrow.zero,X.ident]

theorem injective (X : Pasting.Simp) : Function.Injective (vertex X) := by
  classical
  let l (x : X.obj 0) : Equiv.Perm (Option (X.obj 0)) := Equiv.swap none (some x)
  intro x y h
  have t := congrArg (extend l) h
  rw [recover,recover] at t
  have r := congrArg (fun p : Equiv.Perm (Option (X.obj 0)) => p none) (mark_injective t)
  simpa only [l,Equiv.swap_apply_left,Option.some.injEq] using r

end
end WeakUnits.Geometry.VertexLabels
