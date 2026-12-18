module
public import WeakUnits.OuterSpans

@[expose] public section

/-! # Composites of composable edges, with fixed exterior vertices -/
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

variable (A)

theorem same_base (t : (arr X).obj n) :
    (domBase A).app ((dom X).app t) = (domBase A).app ((cod X).app t) :=
  ((edgeBase A).app t).atLeft.trans ((edgeBase A).app t).atRight.symm

def join {p q : (arr X).obj n} (e : (cod X).app p = (dom X).app q) : (chains A).obj n where
  key :=
    { key := (domBase A).app ((dom X).app p)
      item := fun i => if i.val = 0 then (dom X).app p else if i.val = 1 then (cod X).app p else
        (cod X).app q
      fits := by
        intro i
        change Fin 3 at i
        have r : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases r with rfl|rfl|rfl
        · rfl
        · exact (same_base A p).symm
        · exact (same_base A q).symm.trans ((congrArg (domBase A).app e.symm).trans
            (same_base A p).symm) }
  item j := if j.val = 0 then p else q
  fits := by
    intro j
    change Fin 2 at j
    have t : j = 0 ∨ j = 1 := by omega
    rcases t with rfl|rfl
    · exact Boundary.Pair.ext rfl rfl
    exact Boundary.Pair.ext e.symm rfl

theorem of_legs {t : (tri X).obj n} {p q : (arr X).obj n}
    (e : (cod X).app p = (dom X).app q) (u : (legMap X .fst).app t = p)
    (v : (legMap X .snd).app t = q) : (strip A).app t = join A e :=
  chain_ext A u v

def Binary (A : Boundary (restrict W.step X) Z) := A.Spinal (rep C.pt 2)

variable {A}

theorem Binary.exists_tri (k : Binary A) (e : (cod X).app f = (dom X).app g) :
    ∃ t, Tri X f g t := by
  obtain ⟨v⟩ := Pasting.TrivialFibration.contracts k
  have a := v.right (join A e)
  refine ⟨_,v.sectionMap.app (join A e),?_,?_,rfl⟩
  · exact congrArg (fun u : (chains A).obj 0 => u.item (0 : Fin 2)) a
  · exact congrArg (fun u : (chains A).obj 0 => u.item (1 : Fin 2)) a

abbrev Same (A : Boundary (restrict W.step X) Z) := Rel (edgeBase A)
abbrev Linked (A : Boundary (restrict W.step X) Z) := Rel (domBase A)

theorem same_ends (e : Same A f g) :
    (dom X).app f = (dom X).app g ∧ (cod X).app f = (cod X).app g :=
  ⟨congrArg Boundary.Pair.left e.fixed,congrArg Boundary.Pair.right e.fixed⟩

theorem still_ends {u : (arr X).obj 1} (e : Still (edgeBase A) u) (i) :
    (dom X).app u = (ob X).constant ((dom X).app (atEnd u i)) 1 ∧
      (cod X).app u = (ob X).constant ((cod X).app (atEnd u i)) 1 :=
  ⟨congrArg Boundary.Pair.left (e.atEnd i),congrArg Boundary.Pair.right (e.atEnd i)⟩

end
end Outer

end Positive
end WeakUnits.Theta
