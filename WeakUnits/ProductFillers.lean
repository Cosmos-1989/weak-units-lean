module
public import WeakUnits.RelativeProducts

@[expose] public section

/-! # Simultaneous extension of supported sieves over a common base -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

namespace Pack
variable (p : Pack A B)

include p in
theorem good (d : ∀ i, Good (B i) S) : Good A S := by
  refine ⟨p.fixed,?_⟩
  intro x D k K U V j w a q b r l e
  have s (i : I) := (d i).fill D k j w (a.post ((p.proj i).val x))
    (q.post ((p.proj i).power V)) (b.post (p.key i))
    (PartialMap.ext fun t g => (p.over i _).trans (congrArg (p.key i).app (Pasting.val_eq r t g)))
    (fun f z => PartialMap.ext fun t g =>
      (p.over i _).trans (congrArg (p.key i).app (Pasting.val_eq (l f z) t g)))
    (Label.ext fun f z => PartialMap.ext fun t g =>
      (congrArg ((p.proj i).val _).app (Pasting.val_eq (Label.at_eq e f z) t g)).trans
        ((p.proj i).natural f _))
  obtain ⟨u,h,v⟩ := p.sections_over (x := x) b (fun i => (s i).choose)
    (fun i => (s i).choose_spec.2.1)
  refine ⟨u,PartialMap.ext fun t g => p.ext ?_ (fun i => ?_),h,
    Label.ext fun f z => PartialMap.ext fun t g => p.ext ?_ (fun i => ?_)⟩
  · exact (Pasting.val_eq h t _).trans (Pasting.val_eq r t g).symm
  · exact (Pasting.val_eq (v i) t _).trans (Pasting.val_eq (s i).choose_spec.1 t g)
  · exact (p.fixed f _).trans ((Pasting.val_eq h t g).trans (Pasting.val_eq (l f z) t g).symm)
  exact ((p.proj i).natural f _).trans
    ((congrArg ((T i).act f).app (Pasting.val_eq (v i) t g)).trans
      (Pasting.val_eq (Label.at_eq (s i).choose_spec.2.2 f z) t g))
end Pack
end
end Boundary
end Positive
end WeakUnits.Theta
