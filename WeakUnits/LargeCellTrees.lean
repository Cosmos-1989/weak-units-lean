module
public import WeakUnits.SmallCylinderTests

@[expose] public section

/-! # Cellular factorization with a large set of generators and small arities -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
variable {G : Test n → Prop} {f : Hom X Y}

structure Problem (G : Test n → Prop) (Y : Space.{1} n) extends Test n where
  allowed : G toTest
  target : Hom space Y

/-- A free cell records its boundary and the image requested in the
    base. Only simplices outside the attaching part need new names. -/
inductive Tree (G : Test n → Prop) (f : Hom X Y) : Shape n → Nat → Type 1 where
  | seed {p : Shape n} {k : Nat} (x : X.pt p k) : Tree G f p k
  | node {p : Shape n} {k : Nat} (i : Problem G Y) (a : ∀ {q l}, i.face.obj.pt q l → Tree G f q l)
      (t : i.space.pt p k) (h : ¬ i.face.has t) : Tree G f p k

namespace Tree
variable {i : Problem G Y}

abbrev Input (f : Hom X Y) (i : Problem G Y) :=
  ∀ {p k}, i.face.obj.pt p k → Tree G f p k

def plug (a : Input f i) (t : i.space.pt p k) : Tree G f p k :=
  if h : i.face.has t then a ⟨t,h⟩ else .node i a t h

theorem inside (a : Input f i) (x : i.face.obj.pt p k) : plug a x.val = a x :=
  dite_eq_left x.property

theorem outside (a : Input f i) (t : i.space.pt p k) (h : ¬ i.face.has t) :
    plug a t = .node i a t h := dite_eq_right h

def base : Tree G f p k → Y.pt p k
  | .seed x => f.app x
  | .node i _ t _ => i.target.app t

def res (b : Op p q) (s : Delta k l) : Tree G f q l → Tree G f p k
  | .seed x => .seed (X.res b s x)
  | .node i a t _ => plug a (i.space.res b s t)

structure Match (a : Input f i) : Prop where
  target : ∀ {p k} (x : i.face.obj.pt p k), base (a x) = i.target.app x.val
  natural : ∀ {p q k l} (b : Op p q) (s : Delta k l) (x : i.face.obj.pt q l),
    res b s (a x) = a (i.face.obj.res b s x)

/-- A stable predicate on the initial space controls the allowed
    leaves. The same tree can be read in any larger part. -/
inductive Good (S : Part X) : ∀ {p k}, Tree G f p k → Prop where
  | seed {p : Shape n} {k : Nat} (x : X.pt p k) (h : S.has x) : Good S (.seed x)
  | node {p : Shape n} {k : Nat} {i : Problem G Y} {a : Input f i}
      (sub : ∀ {q l} (u : i.face.obj.pt q l), Good S (a u)) (e : Match a)
      (t : i.space.pt p k) (h : ¬ i.face.has t) : Good S (.node i a t h)

end Tree

end
end WeakUnits.Rezk.Kan
