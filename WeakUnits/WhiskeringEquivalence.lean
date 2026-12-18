module
public import WeakUnits.ParameterizedCancellation

@[expose] public section

/-! # Invertible arrows act by homotopy equivalences on every shape of each hom -/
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

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

variable {f f' : Map K (Room X x a b)} {g g' : Map K (Room X x b c)} {r r' : Map K (Room X x a c)}

open Pasting (identity)

theorem inverse {u : Vertex X a b} (w : Invertible (ground X) u.val) :
    ∃ v : Vertex X b a, Cancels (ground X) u.val v.val ∧ Cancels (ground X) v.val u.val := by
  obtain ⟨v,h⟩ := w
  exact ⟨⟨v,h.forward.symm.trans u.property.2,h.backward.trans u.property.1⟩,h.left,h.right⟩

theorem left_equiv (k : (ground X).Good S.wreathSystem) {u : Vertex X a b}
    (z : Invertible (ground X) u.val) {p : Map (Room X x b c) (Room X x a c)}
    (h : Form (fixed x u _) (identity _) p) : HEquiv p := by
  obtain ⟨v,l,r⟩ := inverse z
  obtain ⟨q,w⟩ := exists_form k (fixed x v (Room X x a c)) (identity (Room X x a c))
  exact ⟨q,cancel_left k r h (w.pre p),cancel_left k l w (h.pre q)⟩

theorem right_equiv (k : (ground X).Good S.wreathSystem) {u : Vertex X b c}
    (z : Invertible (ground X) u.val) {p : Map (Room X x a b) (Room X x a c)}
    (h : Form (identity _) (fixed x u _) p) : HEquiv p := by
  obtain ⟨v,l,r⟩ := inverse z
  obtain ⟨q,w⟩ := exists_form k (identity (Room X x a c)) (fixed x v (Room X x a c))
  exact ⟨q,cancel_right k l h (w.pre p),cancel_right k r w (h.pre q)⟩

theorem left_span (k : (ground X).Good S.wreathSystem) {u : Vertex X a b}
    (z : Invertible (ground X) u.val)
    (w : Form (fixed x u K) g r) (h : TrivialFibration g) : HEquiv r := by
  obtain ⟨q⟩ := h.contracts
  have eq : q.sectionMap.thenMap g = identity _ := Pasting.Map.ext q.right
  have t := w.pre q.sectionMap
  rw [eq] at t
  exact HEquiv.cancel_left (HEquiv.of_contract q |>.cancel_right
    (show HEquiv (q.sectionMap.thenMap g) from
      eq.symm ▸ (show HEquiv (identity _) from ⟨identity _,.refl _,.refl _⟩))) (left_equiv k z t)

theorem right_span (k : (ground X).Good S.wreathSystem) {u : Vertex X b c}
    (z : Invertible (ground X) u.val)
    (w : Form f (fixed x u K) r) (h : TrivialFibration f) : HEquiv r := by
  obtain ⟨q⟩ := h.contracts
  have eq : q.sectionMap.thenMap f = identity _ := Pasting.Map.ext q.right
  have t := w.pre q.sectionMap
  rw [eq] at t
  exact HEquiv.cancel_left (HEquiv.of_contract q |>.cancel_right
    (show HEquiv (q.sectionMap.thenMap f) from
      eq.symm ▸ (show HEquiv (identity _) from ⟨identity _,.refl _,.refl _⟩))) (right_equiv k z t)

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
