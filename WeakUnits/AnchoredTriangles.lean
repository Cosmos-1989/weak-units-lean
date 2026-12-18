module
public import WeakUnits.FanEquivalence

@[expose] public section

/-! # Free anchors from Segal pairs and the two triangle tests -/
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

namespace Shear
open Pasting.Coordinates (Gives joint)
open Pasting.Arc (fibre)
variable (E : Diagram ord)

structure Regular (E : Diagram ord) : Prop where
  kan : ∀ j, KanObject (E.obj j)
  back : ∀ n, KanFibration (E.res (initial (n+1)))
  front : ∀ n, KanFibration (forgetFirst E n)
  split : ∀ n, HEquiv (joint (forgetFirst E n) (E.res (first n)))
  split' : ∀ n, HEquiv (joint (E.res (initial (n+1))) (E.res (last (n+1))))
  left : HEquiv (joint (E.res (first 1)) (E.res (long 1)))
  right : HEquiv (joint (forgetFirst E 1) (E.res (long 1)))
  point : Nonempty ((E.obj (1 : Nat)).obj 0)
  single : ∀ {m} (t u : (E.obj (0 : Nat)).obj m), t = u

variable {E}
theorem triangles (h : Regular E) : Pairwise E := by
  have l : KanFibration (E.res (first 1)) := by
    erw [show first 1 = initial 1 from double rfl rfl]
    exact h.back 0
  exact ⟨fun n => (Pasting.Coordinates.criterion _ _ (h.front n) (h.kan _) (h.kan _)).mpr (h.split n),
    fun n => (Pasting.Coordinates.criterion _ _ (h.back n) (h.kan _) (h.kan _)).mpr (h.split' n),
    (Pasting.Coordinates.criterion _ _ l (h.kan _) (h.kan _)).mpr h.left,
    (Pasting.Coordinates.criterion _ _ (h.front 1) (h.kan _) (h.kan _)).mpr h.right⟩

theorem freely (h : Regular E) : FreeAnchor E := by
  have u := triangles h
  refine ⟨h.kan,h.front,forget_cartesian u,fan u h.kan h.back,?_⟩
  obtain ⟨t⟩ := h.point
  exact ⟨⟨fun _ => (E.obj _).constant t _,fun v _ => ((E.obj _).constant_natural t v).symm⟩,
    fun _ => h.single _ _⟩

end Shear
end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
