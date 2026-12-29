module
public import WeakUnits.RestrictSimplexLabels

@[expose] public section

/-! # Weak equivalences of labelled diagrams are detected on strings of vertices -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Diagram

theorem vertical_weak (A : Diagram C) (u : Arrow l k) (x : C.Obj)
    (z : Points (objects A) n k) (w : Points (objects A) n l)
    (e : (objects A).act u ∘ z = w) :
    HEquiv (A.values.res (a := cell A w x) (b := cell A z x)
      ⟨(delta C).unit (n,x),u,e⟩) := by
  subst w
  exact restrict_weak A u z x

theorem vertex_test (f : A.Hom B) :
    Labels.System.Weak f ↔ HEquiv f.base ∧ (induced f 0).Weak := by
  refine ⟨fun h => ⟨h.1,((weak_iff f).mp h).2 0⟩,?_⟩
  rintro ⟨h,p⟩
  apply (weak_iff f).mpr
  refine ⟨h,?_⟩
  intro k n z x
  let u : Arrow 0 k := Arrow.pick 0
  have d : HEquiv (B.values.res ((Labels.change ((tuples C).map f.base)).map
      (vertical A u z x))) :=
    vertical_weak B u x (Map.app f.base ∘ z) (Map.app f.base ∘ (objects A).act u ∘ z)
      (funext fun i => (Map.natural f.base u (z i)).symm)
  have e : (f.val.val (cell A z x)).thenMap
      (B.values.res ((Labels.change ((tuples C).map f.base)).map (vertical A u z x))) =
      (A.values.res (vertical A u z x)).thenMap
        (f.val.val (cell A ((objects A).act u ∘ z) x)) :=
    Map.ext fun t => (restrict_map f u z x t).symm
  apply HEquiv.cancel_right d
  exact (congrArg HEquiv e).mpr ((restrict_weak A u z x).comp (p _ x))

end Diagram

end
end WeakUnits.Theta.Positive.Rect.Algebra
