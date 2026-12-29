module
public import WeakUnits.SpaceOfStrings
public import WeakUnits.TupleColumns

@[expose] public section

/-! # Inner presheaves of values, restriction of strings and the consecutive edge map -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {I J L : Type}

abbrev Verts (I : Type) (n : Nat) := Fin (n+1) → I

structure Rows (C : Cat) (I : Type) where
  obj : ∀ {n : Nat}, Verts I n → Pre C
  kan : ∀ {n : Nat} (z : Verts I n) x, KanObject ((obj z).obj x)
  res : ∀ {m n} (u : Arrow m n) (z : Verts I n),
    Transform (obj z) (obj (z ∘ atV u))
  ident : ∀ {n} (z : Verts I n), res (Arrow.ident n) z = Transform.id (obj z)
  comp : ∀ {p m n} (u : Arrow p m) (v : Arrow m n) (z : Verts I n),
    (res v z).thenMap (res u (z ∘ atV v)) = res (u.comp v) z

namespace Rows
variable {A : Rows C I} {B : Rows C J} {D : Rows C L} {r : I → J} {s : J → L}

structure Mor (A : Rows C I) (B : Rows C J) (r : I → J) where
  val : ∀ {n} (z : Verts I n), Transform (A.obj z) (B.obj (r ∘ z))
  natural : ∀ {m n} (u : Arrow m n) (z : Verts I n),
    (A.res u z).thenMap (val (z ∘ atV u)) = (val z).thenMap (B.res u (r ∘ z))

def Mor.Weak (f : Mor A B r) := ∀ {n} (z : Verts I n) x, HEquiv ((f.val z).val x)

def Mor.follow (f : Mor A B r) (g : Mor B D s) : Mor A D (s ∘ r) where
  val z := (f.val z).thenMap (g.val (r ∘ z))
  natural u z := (congrArg (fun e => Transform.thenMap e (g.val (r ∘ z ∘ atV u)))
    (f.natural u z)).trans (congrArg (f.val z).thenMap (g.natural u (r ∘ z)))

theorem Mor.Weak.follow {f : Mor A B r} {g : Mor B D s} (h : f.Weak) (k : g.Weak) :
    (f.follow g).Weak := fun z x => (h z x).comp (k _ _)

open Unital.Extension.Pin (unitStep)

abbrev edge (z : Verts I n) (i : Fin n) := z ∘ atV (unitStep i).val

abbrev links (A : Rows C I) (z : Verts I n) :=
  Assembly.fullProd (fun i => A.obj (edge z i))

def spine (A : Rows C I) (z : Verts I n) : Transform (A.obj z) (A.links z) :=
  Assembly.gather fun i => A.res (unitStep i).val z

def SegalAt (A : Rows C I) (z : Verts I n) : Prop :=
  ∀ x, HEquiv ((A.spine z).val x)

def Segal (A : Rows C I) := ∀ {n} (z : Verts I n), A.SegalAt z

end Rows

end
end WeakUnits.Theta.Positive.Rect.Algebra
