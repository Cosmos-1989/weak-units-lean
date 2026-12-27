module
public import Geometry.Coordinates
public import Mathlib.Topology.Covering.AddCircle

@[expose] public section

/-! # Realizing an integral cocycle as a circle-valued map on a nerve -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace IntegralPath
variable {J : Ordinary.Category.{0,0}} {a b c : J.Obj}

abbrev Circle := AddCircle (1 : ℝ)

theorem integer_zero (k : ℤ) : ((k : ℝ) : Circle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩

theorem integrate_map {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (p : StdSimplex ℝ A) (w : B → ℝ) :
    ∑ i, (StdSimplex.map f p).weights i * w i = ∑ j, p.weights j * w (f j) := by
  classical
  simp only [Prism.weight,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- An additive edge labelling is specified on objects that are
joined by an arrow. Values on unrelated pairs play no role. -/
structure Cost (J : Ordinary.Category.{0,0}) where
  w : J.Obj → J.Obj → ℤ
  add : ∀ {a b c}, J.Hom a b → J.Hom b c → w a c = w a b + w b c

namespace Cost
variable (d : Cost J)

@[simp] theorem idle (a : J.Obj) : d.w a a = 0 := by
  have h := d.add (J.one a) (J.one a)
  omega

def heights (s : Bar.String J n) (j : Fin (n+1)) : ℤ :=
  d.w (s.obj 0 (by omega)) (s.obj j.val (Nat.le_of_lt_succ j.isLt))

theorem shift (s : Bar.String J n) (f : Pasting.Arrow m n) (i : Fin (m+1)) :
    d.heights s (simplexHom f i) =
      d.heights s (simplexHom f 0) + d.heights (s.res f) i :=
  d.add (s.hom 0 _ (Nat.zero_le _) (f.bound 0 (Nat.zero_le _)))
    (s.hom _ _ (f.mono 0 i.val _ _ (Nat.zero_le _)) (f.bound _ (Nat.le_of_lt_succ i.isLt)))

def integral (s : Bar.String J n) : C(Point n,ℝ) :=
  ⟨fun p => ∑ j, p.weights j * (d.heights s j : ℝ),by fun_prop⟩

theorem res (s : Bar.String J n) (f : Pasting.Arrow m n) (p : Point m) :
    d.integral s (StdSimplex.map (simplexHom f) p) =
      (d.heights s (simplexHom f 0) : ℝ) + d.integral (s.res f) p := by
  let k : ℝ := d.heights s (simplexHom f 0)
  refine (integrate_map (simplexHom f) p (fun j => (d.heights s j : ℝ))).trans ?_
  calc
    _ = ∑ j, p.weights j * (k + (d.heights (s.res f) j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [d.shift s f j,Int.cast_add]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
        StdSimplex.total_of_fintype,one_mul]
      rfl

def angle (s : Bar.String J n) : C(Point n,Circle) :=
  ⟨fun p => (d.integral s p : Circle),(AddCircle.continuous_mk' _).comp (d.integral s).continuous⟩

def simplexMap : Pasting.Map (Bar.nerve J) (singular (TopCat.of Circle)) where
  app {n} s := ((TopCat.of Circle).toSSetObjEquiv (op ⦋n⦌)).symm (d.angle s)
  natural {m n} f s := by
    apply ((TopCat.of Circle).toSSetObjEquiv _).injective
    ext p
    change (d.integral (s.res f) p : Circle) =
      (d.integral s (StdSimplex.map (simplexHom f) p) : Circle)
    rw [d.res s f p,AddCircle.coe_add,integer_zero,zero_add]

def detector : C(space (Bar.nerve J),Circle) := (adj _ _ d.simplexMap).hom

theorem formula (s : Bar.String J n) (p : Point n) :
    d.detector (atSimplex (Bar.nerve J) s p) = (d.integral s p : Circle) :=
  atSimplex_adj d.simplexMap s p

end Cost

end IntegralPath

end
end WeakUnits.Geometry
