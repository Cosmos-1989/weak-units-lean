module
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # Maps and simplicial homotopies over a common parameter space -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

structure Over (Z : Simp) where
  space : Simp
  proj : Map space Z

namespace Over
variable {P Q T D : Over Z}

structure Hom (P Q : Over Z) where
  map : Map P.space Q.space
  base : ∀ {n} (x : P.space.obj n), Q.proj.app (map.app x) = P.proj.app x

def ident (P : Over Z) : Hom P P := ⟨identity _,fun _ => rfl⟩

def Hom.seq (a : Hom P Q) (b : Hom Q T) : Hom P T :=
  ⟨a.map.thenMap b.map,fun x => (b.base _).trans (a.base x)⟩

theorem Hom.ext {a b : Hom P Q} (h : ∀ {n} (t : P.space.obj n), a.map.app t = b.map.app t) :
    a = b := by
  cases a
  cases b
  cases Map.ext h
  rfl

structure Path (a b : Hom P Q) extends Homotopy a.map b.map where
  fixed : ∀ {n} (x : P.space.obj n) t, Q.proj.app (run x t) = P.proj.app x

variable {a b c : Hom P Q}

def Path.pre (s : Path a b) (p : Hom T P) : Path (p.seq a) (p.seq b) :=
  ⟨s.toHomotopy.pre p.map,fun x t => (s.fixed _ t).trans (p.base x)⟩

def Path.post (s : Path a b) (p : Hom Q T) : Path (a.seq p) (b.seq p) :=
  ⟨s.toHomotopy.post p.map,fun x t => (p.base _).trans (s.fixed x t)⟩

inductive Zigzag : Hom P Q → Hom P Q → Prop where
  | step {a b : Hom P Q} : Path a b → Zigzag a b
  | symm {a b : Hom P Q} : Zigzag a b → Zigzag b a
  | trans {a b c : Hom P Q} : Zigzag a b → Zigzag b c → Zigzag a c

namespace Zigzag

theorem refl (a : Hom P Q) : Zigzag a a :=
  .step ⟨⟨fun t _ => a.map.app t,fun u t _ => a.map.natural u t,
    fun _ => rfl,fun _ => rfl⟩,fun x _ => a.base x⟩

theorem of_eq (e : a = b) : Zigzag a b := e ▸ refl a

theorem pre (s : Zigzag a b) (p : Hom T P) : Zigzag (p.seq a) (p.seq b) := by
  induction s with
  | step e => exact .step (e.pre p)
  | symm _ e => exact .symm e
  | trans _ _ h g => exact .trans h g

theorem post (s : Zigzag a b) (p : Hom Q T) : Zigzag (a.seq p) (b.seq p) := by
  induction s with
  | step e => exact .step (e.post p)
  | symm _ e => exact .symm e
  | trans _ _ h g => exact .trans h g

theorem forget (s : Zigzag a b) : Homotopic a.map b.map := by
  induction s with
  | step e => exact .step e.toHomotopy
  | symm _ e => exact .symm e
  | trans _ _ h g => exact .trans h g

end Zigzag

def Equiv (a : Hom P Q) := ∃ b : Hom Q P, Zigzag (a.seq b) (ident P) ∧ Zigzag (b.seq a) (ident Q)

end Over
end WeakUnits.Pasting
