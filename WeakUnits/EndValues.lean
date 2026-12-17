module
public import WeakUnits.EndCoordinates

@[expose] public section

/-! # Transport of end values along arbitrary simplex operators, including degeneracies -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

def atString (E : Bifunctor J) (p : String J n) : Simp := E.obj p.first p.last

def move (E : Bifunctor J) (p : String J n) (u : Arrow m n) :
    Map (E.atString (p.res u)) (E.atString p) := E.res (p.front u) (p.rear u)

theorem move_mul (E : Bifunctor J) (p : String J n) (v : Arrow m n) (u : Arrow k m)
    {l} (t : (E.atString (p.res (u.comp v))).obj l) :
    (E.move p v).app ((E.move (p.res v) u).app t) = (E.move p (u.comp v)).app t :=
  (E.comp (p.front v) (p.rear v) ((p.res v).front u) ((p.res v).rear u) t).trans
    ((congrArg (fun i => (E.res i (J.mul ((p.res v).rear u) (p.rear v))).app t)
      (p.front_mul u v)).trans
        (congrArg (fun j => (E.res (p.front (u.comp v)) j).app t) (p.rear_mul u v)))

theorem bij (E : Bifunctor J) (p : String J n) {u : Arrow m n}
    (h : Onto u) (k) : Function.Injective (@(E.move p u).app k) ∧
    Function.Surjective (@(E.move p u).app k) := by
  have aux {x y : J.Obj} (a : J.Hom p.first x) (b : J.Hom y p.last)
      (e : x = p.first) (r : y = p.last) (g : HEq a (J.one p.first)) (l : HEq b (J.one p.last)) :
      Function.Injective (@(E.res a b).app k) ∧ Function.Surjective (@(E.res a b).app k) := by
    subst x y
    obtain rfl := eq_of_heq g
    obtain rfl := eq_of_heq l
    exact ⟨fun {z w} u => (E.unit z).symm.trans (u.trans (E.unit w)),fun t => ⟨t,E.unit t⟩⟩
  exact aux _ _ (p.first_onto h) (p.last_onto h) (p.front_onto h) (p.rear_onto h)

structure NatMap (E F : Bifunctor J) where
  val : ∀ a b, Map (E.obj a b) (F.obj a b)
  natural : ∀ {a b x y n} (i : J.Hom a x) (j : J.Hom y b) (z : (E.obj x y).obj n),
    (val a b).app ((E.res i j).app z) = (F.res i j).app ((val x y).app z)

def NatMap.on (f : NatMap E F) (p : String J n) : Map (E.atString p) (F.atString p) :=
  f.val p.first p.last

theorem NatMap.comm (f : NatMap E F) (p : String J n) (u : Arrow m n)
    (z : (E.atString (p.res u)).obj k) :
    (f.on p).app ((E.move p u).app z) = (F.move p u).app ((f.on (p.res u)).app z) :=
  f.natural _ _ z

structure Family (E : Bifunctor J) (U : Sub X) where
  val : ∀ {n} (p : String J n) (t : X.obj n), U.has t → (E.atString p).obj n
  natural : ∀ {m n} (u : Arrow m n) (p : String J n) (t : X.obj n) (h : U.has t),
    (E.atString p).act u (val p t h) =
      (E.move p u).app (val (p.res u) (X.act u t) (U.stable u h))

end Bifunctor
end WeakUnits.Bar
