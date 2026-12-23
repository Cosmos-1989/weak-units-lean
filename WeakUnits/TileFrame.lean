module
public import WeakUnits.Ordinary
public import WeakUnits.TileCalculus

@[expose] public section

/-! # A pair of operations on ordinary hom categories -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

structure Bifunctor (A B C : Category.{0,0}) where
  obj : A.Obj → B.Obj → C.Obj
  map : ∀ {a b c d}, A.Hom a b → B.Hom c d → C.Hom (obj a c) (obj b d)
  one : ∀ a b, map (A.one a) (B.one b) = C.one (obj a b)
  mul : ∀ {a b c d e f} (p : A.Hom a b) (q : A.Hom b c) (u : B.Hom d e) (v : B.Hom e f),
    map (A.mul p q) (B.mul u v) = C.mul (map p u) (map q v)

namespace Bifunctor
variable {A B C : Category.{0,0}} {a b c : A.Obj} {d e f : B.Obj} (T : Bifunctor A B C)

def iso (x : Iso A a b) (y : Iso B d e) : Iso C (T.obj a d) (T.obj b e) where
  to := T.map x.to y.to
  inv := T.map x.inv y.inv
  unit := by rw [← T.mul,x.unit,y.unit,T.one]
  counit := by rw [← T.mul,x.counit,y.counit,T.one]

theorem iso_eq {x y : Iso C (T.obj a d) (T.obj b e)} (p : x.to = y.to) : x = y := by
  have h := y.cancel (f := x.inv) (g := y.inv) (by rw [y.counit,← p,x.counit])
  cases x
  cases y
  cases p
  cases h
  rfl

theorem iso_id (a : A.Obj) (b : B.Obj) :
    T.iso (.refl a) (.refl b) = .refl (T.obj a b) :=
  T.iso_eq (T.one a b)

theorem iso_seq (x : Iso A a b) (y : Iso A b c) (u : Iso B d e) (v : Iso B e f) :
    T.iso (x.trans y) (u.trans v) = (T.iso x u).trans (T.iso y v) :=
  T.iso_eq (T.mul x.to y.to u.to v.to)
end Bifunctor

structure Frame where
  Obj : Type
  prod : Obj → Obj → Obj
  assoc : ∀ a b c, prod (prod a b) c = prod a (prod b c)
  hom : Obj → Obj → Category.{0,0}
  vert : ∀ {a b c}, Bifunctor (hom a b) (hom b c) (hom a c)
  hor : ∀ {a b c d}, Bifunctor (hom a b) (hom c d) (hom (prod a c) (prod b d))

namespace Frame
/-- An extra symbol in each hom handles unmatched products. -/
inductive Box (T : Frame)
  | blank (p q : T.Obj)
  | node {p q : T.Obj} {x y : (T.hom p q).Obj} (f : Iso (T.hom p q) x y)

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}
abbrev point (a : (T.hom p q).Obj) := Box.node (T := T) (p := p) (q := q) (Iso.refl a)
end Frame

end
end WeakUnits.Tiles
