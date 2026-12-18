module
public import WeakUnits.OuterMotion

@[expose] public section

/-! # Congruence of Segal composition in the strict fibres -/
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

theorem compatible {u v : (tri X).obj 0} (k : Binary A)
    (p : Rel (extremities A) ((strip A).app u) ((strip A).app v)) :
    Same A ((legMap X .out).app u) ((legMap X .out).app v) := by
  obtain ⟨t,e,b⟩ := Pasting.Arc.lift_rel (p := strip A) (Pasting.TrivialFibration.kan k) p u rfl
  have g := Pasting.Arc.same_fibre (p := strip A) k b
  refine Rel.trans (b := (legMap X .out).app t) ?_ ?_
  · exact Pasting.Arc.along (legMap X .out) (Pasting.identity A.ends)
      (Pasting.Map.ext (edge_out A)) e
  exact Pasting.Arc.along (legMap X .out) (extremities A) (Pasting.Map.ext (edge_out A)) g

theorem Binary.compose (k : Binary A) (m : Tri X f g r) (p : Tri X h j s)
    (e : Same A f h) (t : Same A g j) : Same A r s := by
  obtain ⟨u,rfl,rfl,rfl⟩ := m
  obtain ⟨v,rfl,rfl,rfl⟩ := p
  have l := (middle u).trans (same_ends t).1
  apply compatible k
  refine Rel.trans (Rel.of_eq (of_legs A (middle u) rfl rfl)) ?_
  exact (move_second t (middle u) l).trans ((move_first e l (middle v)).trans
    (Rel.of_eq (of_legs A (middle v) rfl rfl).symm))

theorem Binary.left (k : Binary A) (m : Tri X f g r)
    (e : Same A f ((one X).app ((dom X).app g))) : Same A r g :=
  k.compose m (tri_left g) e (.refl _)

theorem Binary.right (k : Binary A) (m : Tri X f g r)
    (e : Same A g ((one X).app ((cod X).app f))) : Same A r f :=
  k.compose m (tri_right f) (.refl _) e

end
end Outer

end Positive
end WeakUnits.Theta
