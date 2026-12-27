module
public import Geometry.Transfer
public import WeakUnits.NerveHomology

@[expose] public section

/-! # Points and paths in the geometric realization of a simplicial set -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

def atSimplex (X : Pasting.Simp) (s : X.obj n) : C(Point n,space X) :=
  (space X).toSSetObjEquiv (op ⦋n⦌) ((universal X).app s)

theorem atSimplex_act (a : Pasting.Arrow m n) (s : X.obj n) (p : Point m) :
    atSimplex X (X.act a s) p = atSimplex X s (StdSimplex.map (simplexHom a) p) :=
  congrArg (fun t => (space X).toSSetObjEquiv (op ⦋m⦌) t p) ((universal X).natural a s)

theorem atSimplex_map (f : Pasting.Map X Y) (s : X.obj n) (p : Point n) :
    realize f (atSimplex X s p) = atSimplex Y (f.app s) p :=
  congrArg (fun g => (space Y).toSSetObjEquiv (op ⦋n⦌)
    (Pasting.Map.app g s) p) (universal_natural f)

theorem atSimplex_adj (a : Pasting.Map X (singular B)) (s : X.obj n) (p : Point n) :
    adj X B a (atSimplex X s p) = B.toSSetObjEquiv (op ⦋n⦌) (a.app s) p := by
  have e : (universal X).thenMap (extract (TopCat.toSSet.map (adj X B a))) = a := by
    apply (adj _ _).injective
    rw [adj_post,universal_eq,Category.id_comp]
  exact congrArg (fun g => B.toSSetObjEquiv (op ⦋n⦌) (Pasting.Map.app g s) p) e

def vertex (X : Pasting.Simp) (x : X.obj 0) := atSimplex X x (StdSimplex.single 0)

theorem end_vertex (s : X.obj 1) (i : Fin 2) :
    atSimplex X s (StdSimplex.single i) = vertex X (X.act (Cylinder.const i 0) s) := by
  rw [vertex,atSimplex_act,StdSimplex.map_single]
  rfl

namespace IntegralPath

variable {J : Ordinary.Category.{0,0}} {a b : J.Obj}

def point (a : J.Obj) := vertex (Bar.nerve J) (Bar.String.const a 0)

def path (e : J.Hom a b) : Path (point a) (point b) where
  toFun t := atSimplex (Bar.nerve J) (Integral.edge e) (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by
    rw [StdSimplex.homeomorphI_symm_zero,end_vertex]
    rfl
  target' := by
    rw [StdSimplex.homeomorphI_symm_one,end_vertex]
    rfl

end IntegralPath

end
end WeakUnits.Geometry
