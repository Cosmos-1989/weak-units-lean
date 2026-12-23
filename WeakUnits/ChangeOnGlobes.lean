module
public import WeakUnits.GeneratorClasses

@[expose] public section

/-! # Change of the endpoints on a family of generating globes -/
namespace WeakUnits.Theta.Site
open Pasting (Simp Map Sub PartialMap Arrow KanFibration)
variable {C : Cat} {P : SetPre C} {A B : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
  {Y : Pre C} {m n k : Nat}

namespace Globes
variable (D : Globes A B U I)

open Pasting.Arc (atEnd Rel Joins Realizes)
open PathRestriction (point disregard)
variable {E : Part P} (i : Below B E) (e : Fin 2 → (space E Y).obj 0)

variable {D i e}

theorem Representatives.related (R : Representatives D i e) (h : ∀ j, Nonempty (R.letters j)) :
    Rel (select Y D.old) (restricted i e 0) (restricted i e 1) := by
  obtain ⟨s,l,r⟩ := Indexed.edge ((onGenerators D i e).app
    (R.extend (fun j => Classical.choice (h j))))
  exact Pasting.Arc.Rel.step (u := s) ⟨_,r⟩ (l 0) (l 1)

def pair {X : Simp} (a b : X.obj 0) (j : Fin 2) := if j = 0 then a else b

theorem change (k : InjectiveFibrant Y)
    {a b c d : (space E Y).obj 0} {g h : (space B Y).obj 1}
    (f : Representatives D i (pair a c)) (l : ∀ j, Nonempty (f.letters j))
    (r : Representatives D i (pair b d))
    (x : (select Y i).app a = atEnd g 0) (y : (select Y i).app b = atEnd g 1)
    (m : (select Y D.old).app g = (select Y D.old).app h)
    (u : Joins (select Y i) h c d) : Joins (select Y i) g a b :=
  Pasting.Arc.change_generators (select_fib k i) (select_fib k D.old) x y m
    (f.related l) (f.realizes k) (r.realizes k) u

end Globes
end WeakUnits.Theta.Site
