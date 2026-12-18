module
public import WeakUnits.ProbeFibration
public import WeakUnits.FibrationCancellation

@[expose] public section

/-! # Factorization through the objectwise image of a positive morphism -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Range
variable (a : Mor P Q)

def image : Space W where
  obj x :=
    { obj := fun n => {t : (Q.obj x).obj n // ∃ s, (a.val x).app s = t}
      act := fun u t => ⟨(Q.obj x).act u t.val,by
        obtain ⟨s,e⟩ := t.property
        exact ⟨(P.obj x).act u s,((a.val x).natural u s).trans (congrArg ((Q.obj x).act u) e)⟩⟩
      ident := fun t => Subtype.ext ((Q.obj x).ident t.val)
      comp := fun f g t => Subtype.ext ((Q.obj x).comp f g t.val) }
  act f h :=
    { app := fun t => ⟨(Q.act f h).app t.val,by
        obtain ⟨s,e⟩ := t.property
        exact ⟨(P.act f h).app s,(a.natural f h s).trans (congrArg (Q.act f h).app e)⟩⟩
      natural := fun u t => Subtype.ext ((Q.act f h).natural u t.val) }
  ident t := Subtype.ext (Q.ident t.val)
  comp f g h l t := Subtype.ext (Q.comp f g h l t.val)

def incl : Mor (image a) Q where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

def onto : Mor P (image a) where
  val x := ⟨fun t => ⟨(a.val x).app t,t,rfl⟩,fun u t => Subtype.ext ((a.val x).natural u t)⟩
  natural f h t := Subtype.ext (a.natural f h t)

theorem mono : (incl a).Monic := fun _ _ _ _ e => Subtype.ext e

theorem surjective (x : C.Obj) (n : Nat) : Function.Surjective (@((onto a).val x).app n) := by
  rintro ⟨t,s,e⟩
  exact ⟨s,Subtype.ext e⟩

theorem injective (R : Space W) (n : Nat) :
    Function.Injective (@((onto a).into R).app n) := by
  intro p q e
  apply Mor.ext
  rintro x m ⟨t,u⟩
  obtain ⟨s,rfl⟩ := surjective a x m t
  exact congrArg (fun b : (P.maps R).obj n => (b.val x).app (s,u)) e

end Range
end

end Positive
end WeakUnits.Theta
