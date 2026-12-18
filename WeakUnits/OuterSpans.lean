module
public import WeakUnits.OuterSimplex

@[expose] public section

/-! # Assembling and detecting the binary Segal spine in every simplicial degree -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

variable {f g h j r s : (arr X).obj 0} {a b c : (ob X).obj 0}

theorem tri_left (f : (arr X).obj 0) :
    Tri X ((one X).app ((dom X).app f)) f f := by
  have h := segment (X := X) (n := 1) f 0 0 1 (by decide) (by decide) (by decide)
  have a : part (X.level 0) C.pt 1 f 0 0 (by decide) (by decide) =
      (one X).app ((dom X).app f) :=
    entry_idle (K := X.level 0) f (allId C.pt 1) 0 (Nat.zero_le _)
  erw [a,part_single (K := X.level 0) (x := C.pt) f] at h
  exact h

theorem tri_right (f : (arr X).obj 0) :
    Tri X f ((one X).app ((cod X).app f)) f := by
  have h := segment (X := X) (n := 1) f 0 1 1 (by decide) (by decide) (by decide)
  have a : part (X.level 0) C.pt 1 f 1 1 (by decide) (by decide) =
      (one X).app ((cod X).app f) :=
    entry_idle (K := X.level 0) f (allId C.pt 1) 1 (Nat.le_refl _)
  erw [a,part_single (K := X.level 0) (x := C.pt) f] at h
  exact h

variable (A)
abbrev domBase := A.proj (pt C)
abbrev edgeBase := A.endpoint C.pt
abbrev chains := (A.spans (rep C.pt 2)).space
abbrev strip := (A.spine (rep C.pt 2)).map

def endsOf (e : (chains A).obj n) : A.Pair n :=
  ⟨e.key.key,e.key.item 0,e.key.item 2,e.key.fits 0,e.key.fits 2⟩

def extremities : Map (chains A) A.ends := ⟨endsOf A,fun _ _ => rfl⟩

theorem edge_out (u : (tri X).obj n) :
    (edgeBase A).app ((legMap X .out).app u) = (extremities A).app ((strip A).app u) :=
  Boundary.Pair.ext ((dom_out u).trans (congrArg Boundary.Pair.left (A.meeting u (0 : Fin 2))))
    ((cod_out u).trans (congrArg Boundary.Pair.right (A.meeting u (1 : Fin 2))))

theorem chain_ext {p q : (chains A).obj n}
    (e : p.item (0 : Fin 2) = q.item (0 : Fin 2)) (k : p.item (1 : Fin 2) = q.item (1 : Fin 2)) : p = q := by
  have w (j : Fin 2) : p.item j = q.item j := by
    have t : j = 0 ∨ j = 1 := by omega
    rcases t with rfl|rfl <;> assumption
  have u (j : Fin 2) := (p.fits j).symm.trans
    ((congrArg (edgeBase A).app (w j)).trans (q.fits j))
  apply Pasting.Over.Fields.Record.ext _ w
  apply Pasting.Over.Fields.Record.ext (congrArg Boundary.Pair.key (u 0))
  intro i
  change Fin 3 at i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact congrArg Boundary.Pair.left (u 0)
  · exact congrArg Boundary.Pair.right (u 0)
  · exact congrArg Boundary.Pair.right (u 1)

end
end Outer

end Positive
end WeakUnits.Theta
