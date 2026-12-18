module
public import WeakUnits.FanDiagram

@[expose] public section

/-! # Descent from anchored fans to the unanchored coherent choice of repeats -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Bar.Diagram (NatMap)
open Bar.Diagram.Deform (along CartesianAlong)
variable (E : Diagram ord) (i : I)

def forgetFirst (E : Diagram ord) (n : Nat) : Map (E.obj (n+1)) (E.obj n) :=
  E.res (up.val n)

theorem forget_square {m n : Nat} (f : ord.Hom m n) (t : (E.obj (n+1)).obj k) :
    (forgetFirst E m).app ((E.res (add.map f)).app t) =
      (E.res f).app ((forgetFirst E n).app t) :=
  (E.comp _ _ t).trans (E.comp f (up.val n) t).symm

structure FreeAnchor (E : Diagram ord) : Prop where
  kan : ∀ j, KanObject (E.obj j)
  lift : ∀ n, KanFibration (forgetFirst E n)
  cart : ∀ {m n : Nat} (f : ord.Hom m n),
    Pasting.Over.Cartesian (forgetFirst E n) (forgetFirst E m) (forget_square E f)
  fan : ∀ n, HEquiv (allRays E n)
  start : ∃ s : Map (E.obj (0 : Nat)) (E.obj (1 : Nat)),
    ∀ {m} (t : (E.obj (0 : Nat)).obj m), (forgetFirst E 0).app (s.app t) = t

theorem remove_anchor (h : FreeAnchor E) : HEquiv ((entries E i).eval (origin I)) := by
  have k : ∀ j, KanObject ((entries E i).obj j) := fun j => h.kan (j i)
  have l : ∀ j, KanFibration ((drop E i).val j) := fun j => h.lift (j i)
  have c := Bar.Diagram.Deform.at_fibre (drop E i) (origin I) (includeAll I) (tip I) l k
    (fun j => h.cart ((includeAll I).val j i)) (fun j => h.cart ((tip I).val j i))
  obtain ⟨s,w⟩ := h.start
  exact Pasting.Over.descend _ _ _ ((drop E i).kan l) (l (origin I)) (Bar.Diagram.limit_kan k)
    c (fan_equiv E i h.kan h.fan) s w


end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
