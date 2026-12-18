module
public import WeakUnits.PushoutTest

@[expose] public section

/-! # Cobase change along an arbitrary map of simplicial presheaves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

namespace Cobase
variable (a : Transform X Y) (b : Transform X Z)

inductive Glue (x : C.Obj) (n : Nat) :
    (Y.obj x).obj n ⊕ (Z.obj x).obj n → (Y.obj x).obj n ⊕ (Z.obj x).obj n → Prop
  | pair (t : (X.obj x).obj n) : Glue x n (.inl ((a.val x).app t)) (.inr ((b.val x).app t))

abbrev Point (x : C.Obj) (n : Nat) := Quot (Glue a b x n)

def west (s : (Y.obj x).obj n) : Point a b x n := Quot.mk _ (.inl s)
def east (s : (Z.obj x).obj n) : Point a b x n := Quot.mk _ (.inr s)

theorem eqn (t : (X.obj x).obj n) :
    west a b ((a.val x).app t) = east a b ((b.val x).app t) := Quot.sound (.pair t)

def descend {D : Type} (f : (Y.obj x).obj n → D) (g : (Z.obj x).obj n → D)
    (e : ∀ t, f ((a.val x).app t) = g ((b.val x).app t)) : Point a b x n → D :=
  Quot.lift (Sum.elim f g) (by rintro _ _ ⟨t⟩; exact e t)

def pull (u : Arrow m n) : Point a b x n → Point a b x m :=
  descend a b (fun s => west a b ((Y.obj x).act u s))
    (fun s => east a b ((Z.obj x).act u s)) fun t =>
      (congrArg (west a b) ((a.val x).natural u t).symm).trans
        ((eqn a b _).trans (congrArg (east a b) ((b.val x).natural u t)))

def pre (f : C.hom x y) : Point a b y n → Point a b x n :=
  descend a b (fun s => west a b ((Y.act f).app s))
    (fun s => east a b ((Z.act f).app s)) fun t =>
      (congrArg (west a b) (a.natural f t).symm).trans
        ((eqn a b _).trans (congrArg (east a b) (b.natural f t)))

def obj : Pre C where
  obj x :=
    { obj := Point a b x
      act := pull a b
      ident := by
        intro n t
        refine Quot.inductionOn t ?_
        rintro (s|s)
        · exact congrArg (west a b) ((Y.obj _).ident s)
        exact congrArg (east a b) ((Z.obj _).ident s)
      comp := by
        intro m n k u v t
        refine Quot.inductionOn t ?_
        rintro (s|s)
        · exact congrArg (west a b) ((Y.obj _).comp u v s)
        exact congrArg (east a b) ((Z.obj _).comp u v s) }
  act f := ⟨pre a b f,by
    intro m n u t
    refine Quot.inductionOn t ?_
    rintro (s|s)
    · exact congrArg (west a b) ((Y.act f).natural u s)
    exact congrArg (east a b) ((Z.act f).natural u s)⟩
  ident := by
    intro x n t
    refine Quot.inductionOn t ?_
    rintro (s|s)
    · exact congrArg (west a b) (Y.ident s)
    exact congrArg (east a b) (Z.ident s)
  comp := by
    intro x y z n f g t
    refine Quot.inductionOn t ?_
    rintro (s|s)
    · exact congrArg (west a b) (Y.comp f g s)
    exact congrArg (east a b) (Z.comp f g s)

def left : Transform Y (obj a b) :=
  ⟨fun _ => ⟨west a b,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def right : Transform Z (obj a b) :=
  ⟨fun _ => ⟨east a b,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def glue (f : Transform Y T) (g : Transform Z T) (e : a.thenMap f = b.thenMap g) :
    Transform (obj a b) T where
  val x := ⟨descend a b (f.val x).app (g.val x).app (apply_eq e),by
    intro m n u t
    refine Quot.inductionOn t ?_
    rintro (s|s)
    · exact (f.val x).natural u s
    exact (g.val x).natural u s⟩
  natural := by
    intro x y n u t
    refine Quot.inductionOn t ?_
    rintro (s|s)
    · exact f.natural u s
    exact g.natural u s

theorem pushout : Pushout a b (left a b) (right a b) := by
  refine ⟨Transform.ext (fun _ _ t => eqn a b t), fun f g e => ⟨glue a b f g e,rfl,rfl⟩,?_⟩
  intro T u v h k
  apply Transform.ext
  intro x n t
  refine Quot.inductionOn t ?_
  rintro (s|s)
  · exact apply_eq h s
  exact apply_eq k s

theorem mono (m : Mono a) : Mono (right a b) := by
  intro x n
  let j : Test C := ⟨_,_,a,m⟩
  let f (t : (Y.obj x).obj n) := if h : j.Old t then some ((b.val x).app (j.read h)) else none
  have e (t : (X.obj x).obj n) : f ((a.val x).app t) = some ((b.val x).app t) := by
    unfold f
    rw [dite_eq_left (j.source t),j.preimage]
  exact fun _ _ h => Option.some.inj (congrArg (descend a b f some e) h)

end Cobase

end
end SmallObject
end WeakUnits.Theta
