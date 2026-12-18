module
public import WeakUnits.LinkPaths

@[expose] public section

/-! # A local system of sets trivializes over a terminal vertex -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {B : Thin} {x y z w : B.Obj} {a b c : D}


structure Family (B : Thin) (D : Type) where
  val : ∀ {n}, Simplex B n → Links D n
  nat : ∀ {m n} (u : Op m n) (s : Simplex B n), (val s).pull u = val (thenMap u s)

namespace Family
variable (F : Family B D)

def live (x : B.Obj) (a : D) := (F.val (constant (ordinal 0) x)).atPair 0 0 a a

def edge (p : B.le x y) := (F.val (pair p)).atPair 0 1

theorem point (s : Simplex B n) (i : Fin (n+1)) (a : D) :
    F.live (s.app i) a ↔ (F.val s).atPair i i a a := by
  change ((F.val (thenMap (vertex i) s)).atPair 0 0 a a ↔ _)
  rw [← F.nat]; rfl

theorem along (s : Simplex B n) {i j : Fin (n+1)} (p : i ≤ j) (a b : D) :
    F.edge (s.mono (x := i) (y := j) p) a b ↔ (F.val s).atPair i j a b := by
  unfold edge
  rw [← read_pair s i j p,← F.nat]
  rfl

variable {p : B.le x y} {q : B.le y z}

theorem start (h : F.edge p a b) : F.live x a :=
  (F.point (pair p) 0 _).mpr ((F.val (pair p)).src h)

theorem stop (h : F.edge p a b) : F.live y b :=
  (F.point (pair p) 1 _).mpr ((F.val (pair p)).dst h)

theorem move (p : B.le x y) (h : F.live x a) : ∃ b, F.edge p a b :=
  (F.val (pair p)).move ((F.point (pair p) 0 _).mp h) 1

theorem back (p : B.le x y) (h : F.live y b) : ∃ a, F.edge p a b := by
  obtain ⟨a,g⟩ := (F.val (pair p)).move ((F.point (pair p) 1 _).mp h) 0
  exact ⟨a,(F.val (pair p)).rev g⟩

theorem right (h : F.edge p a b) (g : F.edge p a c) : b = c := (F.val (pair p)).det h g
theorem left (h : F.edge p a c) (g : F.edge p b c) : a = b :=
  (F.val (pair p)).det ((F.val _).rev h) ((F.val _).rev g)

theorem mul (h : F.edge p a b) (k : F.edge q b c) : F.edge (B.trans p q) a c :=
  (F.along (triple p q) (i := 0) (j := 2) (by decide) a c).mpr
    ((F.val _).mul ((F.along _ (i := 0) (j := 1) (by decide) _ _).mp h)
      ((F.along _ (i := 1) (j := 2) (by decide) _ _).mp k))

theorem self (h : F.live x a) : F.edge (B.refl x) a a := by
  let s : Simplex B 1 := constant _ x
  have t := (F.point s 0 a).mp h
  unfold edge
  rw [pair_self]
  change (F.val (thenMap (Pasting.repeatAt 0) (constant (ordinal 0) x))).atPair 0 1 a a
  rw [← F.nat]
  exact h

end Family
end Covering
end WeakUnits.Join
