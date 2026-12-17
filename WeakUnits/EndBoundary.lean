module
public import WeakUnits.EndValues

@[expose] public section

/-! # The boundary problem at a string of composable arrows in a homotopy end -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

open Theta (times)

structure Square (f : NatMap E F) (u : Below U V) where
  top : Family E U
  base : Family F V
  comm : ∀ {n} (p : String J n) (t : X.obj n) (h : U.has t),
    (f.on p).app (top.val p t h) = base.val p t (u t h)

def inner (V : Sub X) (n) : Sub (times (simplex n) X) where
  has t := V.has t.2
  stable u _ h := V.stable u h

def sides (V : Sub X) (n) : Sub (times (simplex n) X) where
  has t := (boundary n).has t.1 ∧ V.has t.2
  stable u _ h := ⟨(boundary n).stable u h.1,V.stable u h.2⟩

theorem frame (u : Below U V) (n) : Below ((sides V n).union (inner U n)) (inner V n) :=
  fun t h => h.elim And.right (u t.2)

namespace Square
variable {f : NatMap E F} {u : Below U V} (s : Square f u)

structure Entry (p : String J n) where
  val : ∀ (t : X.obj n), V.has t → (E.atString p).obj n
  agree : ∀ t (h : U.has t), val t (u t h) = s.top.val p t h
  over : ∀ t h, (f.on p).app (val t h) = s.base.val p t h

def bundle : Bundle (nerve J) where
  data p := s.Entry p
  link v p q a b := ∀ g : Map (E.atString q) (E.atString p), HEq g (E.move p v) →
    ∀ t (h : V.has t), (E.atString p).act v (a.val t h) =
      g.app (b.val (X.act v t) (V.stable v h))

variable (p : String J n) (q : s.bundle.Choice (sk (nerve J) n))

def old : PartialMap (sides V n) (E.atString p) where
  val t h := (E.move p t.1).app
    ((q.val (p.res t.1) (drop (X := nerve J) (u := t.1) h.1 p)).val t.2 h.2)
  natural := by
    intro l m v t h
    exact (E.move_mul p t.1 v _).symm.trans
      ((congrArg (E.move p t.1).app
        (q.ok v (p.res t.1) (drop (X := nerve J) (u := t.1) h.1 p) _ HEq.rfl t.2 h.2).symm).trans
          ((E.move p t.1).natural v _))

def provided (a : Family E U) (p : String J n) : PartialMap (inner U n) (E.atString p) where
  val t h := (E.move p t.1).app (a.val (p.res t.1) t.2 h)
  natural v t h := (E.move_mul p t.1 v _).symm.trans
    ((congrArg (E.move p t.1).app (a.natural v (p.res t.1) t.2 h).symm).trans
      ((E.move p t.1).natural v _))

theorem same : (s.old p q).EqualOn (provided s.top p) :=
  fun t l h => congrArg (E.move p t.1).app
    ((q.val (p.res t.1) (drop (X := nerve J) (u := t.1) l.1 p)).agree t.2 h)

noncomputable def rim : PartialMap ((sides V n).union (inner U n)) (E.atString p) :=
  (s.old p q).glue (provided s.top p) (s.same p q)

end Square
end Bifunctor
end WeakUnits.Bar
