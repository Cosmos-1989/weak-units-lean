module
public import WeakUnits.AlgebraMaps

@[expose] public section

/-!
# A strict three-dimensional calculus over a fixed alphabet

Two strict monoidal categories carry the two- and three-arrows.
The source, target and identity maps are strict monoidal functors.
The third product makes this an internal category.
-/
namespace WeakUnits.Rewriting
open Axis
variable {E : Type} {P : Rules} {Z : Three P}

structure Strict3 (E : Type) where
  low : Algebra E
  high : Algebra E
  s : Algebra.Hom high low
  t : Algebra.Hom high low
  e : Algebra.Hom low high
  se : ∀ x, s.app (e.app x) = x
  te : ∀ x, t.app (e.app x) = x
  top : high.hom → high.hom → high.hom
  source : ∀ {a b}, t.app a = s.app b → s.app (top a b) = s.app a
  target : ∀ {a b}, t.app a = s.app b → t.app (top a b) = t.app b
  left : ∀ a, top (e.app (s.app a)) a = a
  right : ∀ a, top a (e.app (t.app a)) = a
  assoc : ∀ {a b c}, t.app a = s.app b → t.app b = s.app c →
    top (top a b) c = top a (top b c)
  interchange : ∀ (d : Axis) {a b c f}, high.fits d a c →
    t.app a = s.app b → t.app c = s.app f →
    high.prod d (top a b) (top c f) = top (high.prod d a c) (high.prod d b f)

namespace Strict3
variable (M : Strict3 E) {a b c f : M.high.hom} {d : Axis}

theorem src_top (h : M.t.app a = M.s.app b) : M.high.src (M.top a b) = M.high.src a := by
  rw [← M.s.src,M.source h,M.s.src]

theorem dst_top (h : M.t.app a = M.s.app b) : M.high.dst (M.top a b) = M.high.dst a := by
  rw [← M.s.dst,M.source h,M.s.dst]

theorem top_id (x : M.low.hom) : M.top (M.e.app x) (M.e.app x) = M.e.app x := by
  simpa only [M.se] using M.left (M.e.app x)

theorem pointwise_id (x : List E) : M.top (M.high.id x) (M.high.id x) = M.high.id x := by
  rw [← M.e.unit,M.top_id]

theorem prod_top (h : M.high.fits d a b) :
    M.high.prod d a b = M.top (M.high.prod d a (M.e.app (M.s.app b)))
      (M.high.prod d (M.e.app (M.t.app a)) b) := by
  have e : M.high.fits d a (M.e.app (M.s.app b)) :=
    fun k => by rw [M.e.src,M.s.src]; exact h k
  rw [← M.interchange _ e (M.se _).symm (M.te _),M.right,M.left]

end Strict3

variable (Z : Three P)

noncomputable def threeAlgebra : Algebra P.Edge where
  hom := Cell3 Z
  src a := a.src.src
  dst a := a.src.dst
  id x := Cell3.id (Cell.id x)
  seq := vertical.lower
  tensor := horizontal.lower
  src_id _ := rfl
  dst_id _ := rfl
  src_seq := by
    intro a b h
    rw [src_lower (d := vertical) (a := a) (b := b) h]
    exact Cell.src_seq h
  dst_seq := by
    intro a b h
    rw [src_lower (d := vertical) (a := a) (b := b) h]
    exact Cell.dst_seq h
  left a := vertical.left a
  right a := vertical.right a
  assoc h k := Axis.assoc (d := vertical) h k
  src_tensor a b := by rw [src_lower (hfit a b)]; exact Cell.src_tensor _ _
  dst_tensor a b := by rw [src_lower (hfit a b)]; exact Cell.dst_tensor _ _
  tensor_id x y := (lower_id Z (d := horizontal) (x := Cell.id x) (y := Cell.id y) trivial).trans
    (congrArg Cell3.id ((free P).tensor_id x y))
  start a := horizontal.left a
  stop a := horizontal.right a
  horizontal a b c := Axis.assoc (hfit a b) (hfit b c)
  interchange h k := Axis.middle h k

noncomputable def threeSource : Algebra.Hom (threeAlgebra Z) (free P) where
  app := Cell3.src
  src _ := rfl
  dst _ := rfl
  unit _ := rfl
  seq a b h := src_lower (d := vertical) (a := a) (b := b) h
  tensor a b := src_lower (hfit a b)

noncomputable def threeTarget : Algebra.Hom (threeAlgebra Z) (free P) where
  app := Cell3.dst
  src a := (Cell3.parallel a).1.symm
  dst a := (Cell3.parallel a).2.symm
  unit _ := rfl
  seq a b h := dst_lower (d := vertical) (a := a) (b := b) h
  tensor a b := dst_lower (hfit a b)

noncomputable def threeUnit : Algebra.Hom (free P) (threeAlgebra Z) where
  app := Cell3.id
  src _ := rfl
  dst _ := rfl
  unit _ := rfl
  seq a b h := (lower_id Z (d := vertical) (x := a) (y := b) h).symm
  tensor a b := (lower_id Z (d := horizontal) (x := a) (y := b) trivial).symm

noncomputable def strict : Strict3 P.Edge where
  low := free P
  high := threeAlgebra Z
  s := threeSource Z
  t := threeTarget Z
  e := threeUnit Z
  se _ := rfl
  te _ := rfl
  top := Cell3.seq
  source := Cell3.src_seq
  target := Cell3.dst_seq
  left := Cell3.left
  right := Cell3.right
  assoc := Cell3.assoc
  interchange := by
    intro d a b c f h m n
    have k : d.Fits (Cell3.src a) (Cell3.src c) := (fits_iff _ _ _).mpr h
    cases d <;> exact Axis.interchange k m n

theorem three_prod (d : Axis) (a b : Cell3 Z) : (threeAlgebra Z).prod d a b = d.lower a b := by
  cases d <;> rfl

end WeakUnits.Rewriting
