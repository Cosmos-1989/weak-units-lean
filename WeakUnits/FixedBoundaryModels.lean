module
public import WeakUnits.FixedBoundaryTest
public import WeakUnits.TopPairInclusion

@[expose] public section

/-! # The pullback test, strict restriction and prescribed component fibres -/
namespace WeakUnits.Theta.BoundaryTest
open Site Pasting
noncomputable section
variable {C D : Cat} {S : Support C} {T : Support D}
    {y : C.Obj} {z w : D.Obj}
/-- All labels and target spaces are quantified. The top fibre
condition appears only in the last implication. -/
def Realizes (S : Support C) (T : Support D) (i : Fun C D) (d : GlobeFaces T (i.obj y) w) : Prop :=
  ∀ (B : SetPre C) (X : Pre D) (a : Transform B.const (X.pull i)),
    ∃ (H : Pre D) (u : Transform H X)
      (r : Transform (H.pull i) B.const) (s : Transform B.const (H.pull i))
      (m : Strata S i d a u),
      FixedBy i a u r ∧ s.thenMap r = .id _ ∧ r.thenMap s = .id _ ∧
      s.thenMap (u.pull i) = a ∧
      (StrictSegal S B → InjectiveFibrant X → T.Segal X →
        T.Segal H ∧ (Zero d X → Components i d a H s S m))

open Collapse
variable {n : Nat} {N : SetPre (theta n)} {X : Pre (theta (n+1))}

def strata (a : Transform N.const (X.pull (Reduction.top n).i)) :
    Strata (Support.thetaSystem n) (Reduction.top n).i (topRim n).toGlobeFaces a (assignedMap a) where
  endpoints p := (TopPair.labelled p a).side
  faces p e := TopPair.labelled_side p a e
  insert p := TopPair.includeAt a p
  projects _ _ _ := rfl
  sum := TopPair.universal a

theorem components (a : Transform N.const (X.pull (Reduction.top n).i))
    (s : StrictSegal (Support.thetaSystem n) N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) X)
    (k : Zero (topRim n).toGlobeFaces X) :
    Components (Reduction.top n).i (topRim n).toGlobeFaces a (assigned a)
      (Basis.sectionAt (d := height (n+1)) a) (Support.thetaSystem n) (strata a) := by
  have h := assigned_boundary a s f k
  refine ⟨h.strict,⟨(assigned a).toPi,fun x => ⟨rfl,h.weak x⟩⟩,assignedLower a,?_,?_⟩
  · intro x t
    exact ((assigned a).obj _).quotient_zero _
  intro p
  exact ⟨TopPair.realize a p,fun c => (TopPair.class_value a p c).symm,h.cells p⟩

theorem realizes (n : Nat) : Realizes (Support.thetaSystem n)
    (Support.thetaSystem (n+1)) (Reduction.top n).i (topRim n).toGlobeFaces := by
  intro B X a
  let b := thetaBasis n
  let j := Reduction.inclusion n
  refine ⟨assigned a,assignedMap a,b.prescribed j a,Basis.sectionAt a,strata a,
    b.fixedBy j a,b.inverse_left j a,b.inverse_right j a,Basis.lift_restrict a,?_⟩
  intro s k l
  have h : SegalFibrant (Support.thetaSystem (n+1)) X :=
    ⟨k,fun x => (exact_mapping _).mp (l x)⟩
  exact ⟨assigned_segal a s h,components a s h⟩

end
end WeakUnits.Theta.BoundaryTest
