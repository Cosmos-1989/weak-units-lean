module
public import Geometry.PrismTopology
public import Mathlib.Topology.Homotopy.TopCat.ToSSet

@[expose] public section

/-! # A simplicial cylinder with singular target gives a continuous family of paths -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

open MonoidalCategory
open scoped unitInterval

variable {X : SSet.{u}} {B : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj B)

def evaluate (x : X _⦋n⦌) : Family n B where
  val {m} a t := B.toSSetObjEquiv (op ⦋m⦌)
    (H.app (op ⦋m⦌) (X.map a.op x,stdSimplex.objEquiv.symm t))
  natural {m k} a t v w := by
    let p : (X ⊗ Δ[1]) _⦋m⦌ := (X.map a.op x,stdSimplex.objEquiv.symm t)
    have e := ConcreteCategory.congr_hom (H.naturality v.op) p
    rw [op_comp,Functor.map_comp]
    exact congrArg (fun y => B.toSSetObjEquiv (op ⦋k⦌) y w) e

theorem change (x : X _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋n⦌) (w : Point m) (q : Point 1) :
    assemble (evaluate H (X.map a.op x)) (w,q) =
      assemble (evaluate H x) (StdSimplex.map a w,q) := by
  obtain ⟨⟨i,z⟩,e⟩ := covers m (w,q)
  obtain ⟨r,s⟩ := Prod.ext_iff.mp e
  change StdSimplex.map (base i) z = w at r
  change StdSimplex.map (tick i) z = q at s
  have d : StdSimplex.map a (StdSimplex.map (base i) z) = StdSimplex.map (base i ≫ a) z :=
    (StdSimplex.map_comp z (base i) a).symm
  rw [← r,← s,d,assembly,assembly]
  simp only [evaluate,op_comp,Functor.map_comp]
  rfl

def paths (x : X _⦋n⦌) : C(Point n,C(I,B)) :=
  ContinuousMap.curry ⟨fun p =>
    assemble (evaluate H x) (p.1,StdSimplex.homeomorphI.symm p.2),by fun_prop⟩

abbrev pathsIn (B : TopCat.{u}) := TopCat.of C(I,B)

def intoPaths : X ⟶ TopCat.toSSet.obj (pathsIn B) where
  app n := ↾fun x => ((pathsIn B).toSSetObjEquiv n).symm (paths H x)
  naturality m n a := by
    ext x
    apply ((pathsIn B).toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro z
    apply ContinuousMap.ext
    intro t
    exact change H x a.unop z (StdSimplex.homeomorphI.symm t)

end Prism

end
end WeakUnits.Geometry
