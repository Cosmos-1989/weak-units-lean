module
public import WeakUnits.ArrowStrip

@[expose] public section

/-! # Associativity on components from four faces of a single ternary diagram -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

variable {f g h i j k l : (arr X).obj 0}

theorem tetra (d : A.Good S.wreathSystem)
    (u : (cod X).app f = (dom X).app g) (v : (cod X).app g = (dom X).app h) :
    ∃ p q r, Tri X f g p ∧ Tri X g h q ∧ Tri X p h r ∧ Tri X f q r := by
  obtain ⟨t,e⟩ := assemble d (triple (K := X.level 0) (x := C.pt) (a := f) (b := g) (c := h) u v)
  let P := part (X.level 0) C.pt 3 t
  have a : P 0 1 (by decide) (by decide) = f :=
    (part_adj (K := X.level 0) t (0 : Fin 3)).trans (e _)
  have b : P 1 2 (by decide) (by decide) = g :=
    (part_adj (K := X.level 0) t (1 : Fin 3)).trans (e _)
  have c : P 2 3 (by decide) (by decide) = h :=
    (part_adj (K := X.level 0) t (2 : Fin 3)).trans (e _)
  have z := segment (X := X) (n := 3) t
  refine ⟨P 0 2 (by decide) (by decide),P 1 3 (by decide) (by decide),
    P 0 3 (by decide) (by decide),?_,?_,?_,?_⟩
  · rw [← a,← b]; exact z _ _ _ _ _ _
  · rw [← b,← c]; exact z _ _ _ _ _ _
  · rw [← c]; exact z _ _ _ _ _ _
  rw [← a]; exact z _ _ _ _ _ _

theorem composable (t : Tri X f g i) : (cod X).app f = (dom X).app g := by
  obtain ⟨w,rfl,rfl,_⟩ := t
  exact middle w

theorem assoc (d : A.Good S.wreathSystem)
    (a : Tri X f g i) (b : Tri X g h j) (c : Tri X i h k) (e : Tri X f j l) : Same A k l := by
  obtain ⟨p,q,r,t,u,v,w⟩ := tetra d (composable a) (composable b)
  have m : Binary A := d.spinal _
  exact (m.compose c v (m.compose a t (.refl _) (.refl _)) (.refl _)).trans
    (m.compose w e (.refl _) (m.compose u b (.refl _) (.refl _)))
end Action
end
end Outer

end Positive
end WeakUnits.Theta
