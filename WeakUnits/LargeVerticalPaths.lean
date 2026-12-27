module
public import WeakUnits.LargeParameterizedLift

@[expose] public section

/-! # Vertical simplicial homotopies and tests on small families -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

def time (n : Nat) : Space.{0} n where
  pt _ k := Delta k 1
  res _ s t := s.comp t
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def boundary (n : Nat) : Part (time n) where
  has t := Const t
  stable _ s _ h := Const.pre h s

def evaluate (h : Hom (cylinder A) B) (i : Fin 2) : Hom A B := (atEnd i A).comp h

inductive Homotopic : Hom A B → Hom A B → Prop where
  | edge (h : Hom (cylinder A) B) : Homotopic (evaluate h 0) (evaluate h 1)
  | refl (f) : Homotopic f f
  | symm {f g} : Homotopic f g → Homotopic g f
  | trans {f g h} : Homotopic f g → Homotopic g h → Homotopic f h

variable {f g : Hom A B}

theorem Homotopic.of_edge (h : Hom (cylinder A) B) (a : evaluate h 0 = f) (b : evaluate h 1 = g) :
    Homotopic f g := a ▸ b ▸ Homotopic.edge h

def cyl (u : Hom A B) : Hom (cylinder A) (cylinder B) :=
  ⟨fun x => (x.1,u.app x.2),fun a s x => Prod.ext rfl (u.nat a s x.2)⟩

theorem Homotopic.pre (e : Homotopic f g) (a : Hom C A) :
    Homotopic (a.comp f) (a.comp g) := by
  induction e with
  | edge h => exact .edge ((cyl a).comp h)
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k

theorem Homotopic.post (e : Homotopic f g) (a : Hom B C) :
    Homotopic (f.comp a) (g.comp a) := by
  induction e with
  | edge h => exact .edge (h.comp a)
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k

def Local {X : Space.{1} n} (f g : Hom X B) : Prop :=
  ∀ d : Family X, ∃ S : Part X, d.In S ∧ Homotopic ((incl S).comp f) ((incl S).comp g)

theorem of_path {X : Space.{u} 1} {Y : Space.{v} 1} {f g : Hom X Y} (h : VPath f g) :
    Homotopic f g := by
  induction h with
  | step e => exact .of_edge e.hom (Hom.ext e.start) (Hom.ext e.finish)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end
end WeakUnits.Rezk.Kan
