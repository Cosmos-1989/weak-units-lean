module
public import WeakUnits.ParameterizedTriangle

@[expose] public section

/-! # The four triangles of a ternary composite with a common parameter -/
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

theorem result_room {t : Map K (X.obj (susp x))}
    (h : Triangle (family X K) x (raw f) (raw g) t) :
    ∃ s, Form f g s ∧ raw s = t := by
  obtain ⟨v,l,u,w⟩ := h
  exact ⟨close v l u,⟨v,l,u,rfl⟩,w⟩

theorem tetra (h : (ground X).Good S.wreathSystem)
    (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) (j : Map K (Room X x c d)) :
    ∃ p q u, Form f g p ∧ Form g j q ∧ Form p j u ∧ Form f q u := by
  let D := family X K
  obtain ⟨t,e⟩ := assemble h (triple (K := D) (x := x) (meet f g) (meet g j))
  let P := part D x 3 t
  have v : P 0 1 (by decide) (by decide) = raw f :=
    (part_adj (K := D) t (0 : Fin 3)).trans (e _)
  have w : P 1 2 (by decide) (by decide) = raw g :=
    (part_adj (K := D) t (1 : Fin 3)).trans (e _)
  have y : P 2 3 (by decide) (by decide) = raw j :=
    (part_adj (K := D) t (2 : Fin 3)).trans (e _)
  have z := segment (X := X) (K := K) (x := x) (n := 3) t
  obtain ⟨p,mp,rp⟩ := result_room (f := f) (g := g) (t := P 0 2 (by decide) (by decide))
    (by rw [← v,← w]; exact z _ _ _ _ _ _)
  obtain ⟨q,mq,rq⟩ := result_room (f := g) (g := j) (t := P 1 3 (by decide) (by decide))
    (by rw [← w,← y]; exact z _ _ _ _ _ _)
  obtain ⟨u,mu,ru⟩ := result_room (f := p) (g := j) (t := P 0 3 (by decide) (by decide))
    (by rw [rp,← y]; exact z _ _ _ _ _ _)
  refine ⟨p,q,u,mp,mq,mu,?_⟩
  unfold Form
  rw [← v,rq,ru]
  exact z _ _ _ _ _ _

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
