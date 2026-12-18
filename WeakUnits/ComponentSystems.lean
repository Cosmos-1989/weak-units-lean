module
public import WeakUnits.VerticalComponents
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # Injective fibrancy of a natural union of components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Pasting (Sub)

structure ComponentSystem (P : Space W) where
  part : ∀ x, Sub (P.obj x)
  closed : ∀ x, Pasting.ComponentsOf.Closed (part x)
  act : ∀ {x y} (f : C.hom x y) (u : W.has f),
    Pasting.ComponentsOf.Preserves (P.act f u) (part y) (part x)

namespace ComponentSystem
variable (A : ComponentSystem P)

def space : Space W where
  obj x := (A.part x).toSimp
  act f u := Pasting.ComponentsOf.cut _ (A.act f u)
  ident t := Subtype.ext (P.ident t.val)
  comp f g a b t := Subtype.ext (P.comp f g a b t.val)

def incl : Mor A.space P := ⟨fun x => (A.part x).incl,fun _ _ _ => rfl⟩

def Lands (f : Mor Q P) := ∀ x, ∀ {n} (t : (Q.obj x).obj n), (A.part x).has ((f.val x).app t)

def lift (f : Mor Q P) (l : A.Lands f) : Mor Q A.space where
  val x := ⟨fun t => ⟨_,l x t⟩,fun u t => Subtype.ext ((f.val x).natural u t)⟩
  natural a u t := Subtype.ext (f.natural a u t)

theorem ext {f g : Mor Q A.space} (h : f.seq A.incl = g.seq A.incl) : f = g :=
  Mor.ext fun x _ t => Subtype.ext (congrArg (fun a => (Mor.val a x).app t) h)

theorem fibrant (k : Fibrant P) : Fibrant A.space := by
  intro X Y a u v b
  obtain ⟨f,e⟩ := k a u v (b.seq A.incl)
  have l : A.Lands f := by
    intro x
    apply Pasting.ComponentsOf.detect (v x) (A.closed x)
    rintro n _ ⟨t,rfl⟩
    exact (congrArg (A.part x).has (congrArg (fun r => (Mor.val r x).app t) e)).mpr
      ((b.val x).app t).property
  exact ⟨A.lift f l,A.ext e⟩

def valid (Q : Space W) : Sub (Q.maps P) where
  has f := A.Lands f
  stable u _ h := by
    intro x n t
    exact h x (t.1,t.2.comp u)

def mapping (Q : Space W) : Pasting.SimpIso (Q.maps A.space) (A.valid Q).toSimp where
  to := ⟨fun p => ⟨p.seq A.incl,fun x _ t => ((p.val x).app t).property⟩,fun _ _ => rfl⟩
  inv := ⟨fun p => A.lift p.val p.property,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end ComponentSystem

end Positive
end WeakUnits.Theta
