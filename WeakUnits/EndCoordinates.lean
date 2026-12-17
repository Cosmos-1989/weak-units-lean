module
public import WeakUnits.CoherentCone
public import WeakUnits.SkeletonUnion

@[expose] public section

/-! # First and last vertices in a two-variable homotopy end -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace String
variable (p : String J n)

def last := p.obj n (Nat.le_refl n)

def rear (u : Arrow m n) : J.Hom (p.res u).last p.last :=
  p.hom _ n (u.bound m (Nat.le_refl _)) (Nat.le_refl _)

theorem rear_mul (u : Arrow k m) (v : Arrow m n) :
    J.mul ((p.res v).rear u) (p.rear v) = p.rear (u.comp v) := p.comp _ _ _ _ _ _

theorem bounds {u : Arrow m n} (h : Onto u) : u.first = 0 ∧ u.last = n := by
  obtain ⟨s,e⟩ := h
  have a : (s.comp u).first = 0 := congrArg Arrow.first e
  have b : (s.comp u).last = n := congrArg Arrow.last e
  exact ⟨Nat.eq_zero_of_le_zero (Nat.le_trans (u.low _ (s.bound _ _)) (Nat.le_of_eq a)),
    Nat.le_antisymm u.last_le (Nat.le_trans (Nat.le_of_eq b.symm) (u.high _ (s.bound _ _)))⟩

theorem first_onto {u : Arrow m n} (h : Onto u) : (p.res u).first = p.first := by
  have g (i hi) (e : i = 0) : p.obj i hi = p.first := by subst i; rfl
  exact g _ _ (bounds h).1

theorem last_onto {u : Arrow m n} (h : Onto u) : (p.res u).last = p.last := by
  have g (i hi) (e : i = n) : p.obj i hi = p.last := by subst i; rfl
  exact g _ _ (bounds h).2

theorem front_onto {u : Arrow m n} (h : Onto u) : HEq (p.front u) (J.one p.first) := by
  have g (i hi) (e : i = 0) : HEq (p.hom 0 i (Nat.zero_le _) hi) (J.one p.first) := by
    subst i
    exact heq_of_eq (p.unit 0 _)
  exact g _ _ (bounds h).1

theorem rear_onto {u : Arrow m n} (h : Onto u) : HEq (p.rear u) (J.one p.last) := by
  have g (i hi) (e : i = n) : HEq (p.hom i n hi (Nat.le_refl _)) (J.one p.last) := by
    subst i
    exact heq_of_eq (p.unit n _)
  exact g _ _ (bounds h).2

end String

structure Bifunctor (J : Category.{0,0}) where
  obj : J.Obj → J.Obj → Simp
  res : ∀ {a b x y}, J.Hom a x → J.Hom y b → Map (obj x y) (obj a b)
  unit : ∀ {a b n} (t : (obj a b).obj n), (res (J.one a) (J.one b)).app t = t
  comp : ∀ {a b x y d e n} (u : J.Hom a x) (v : J.Hom y b)
    (i : J.Hom x d) (j : J.Hom e y) (t : (obj d e).obj n),
    (res u v).app ((res i j).app t) = (res (J.mul u i) (J.mul j v)).app t

end WeakUnits.Bar
