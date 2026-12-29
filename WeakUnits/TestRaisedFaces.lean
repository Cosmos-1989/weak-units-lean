module
public import WeakUnits.RaisedTests

@[expose] public section

/-! # Testing maps on included shapes after changing dimension -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
open DimensionChange
variable {P : Tests V n} {M : SetPre (theta n)}

variable {K : SetPre (theta (n+1))} (e : SetIso (P.nerve X) (K.pull (Reduction.top n).i))

def truncation : Coreflection P.raised K where
  obj := X
  out := (e.to.pull (Reduction.top n).r).seq (projection (Reduction.top n) K)
  lift := by
    intro A p
    let q := DimensionChange.lift (H := Reduction.top n) (A := P.nerve A) p
    refine ⟨q.seq (e.inv.pull (Reduction.top n).r),?_⟩
    refine Eq.trans ?_ (DimensionChange.factor (H := Reduction.top n) (A := P.nerve A) p)
    exact NatMap.ext fun s => congrArg (projection (Reduction.top n) K).app (e.right (q.app s))
  detect := by
    intro A p q eq
    have v : NatMap.seq (X := (P.nerve A).pull (Reduction.top n).r) p (e.to.pull (Reduction.top n).r) =
        q.seq (e.to.pull (Reduction.top n).r) :=
      DimensionChange.detect (Reduction.inclusion n) (M := K) eq
    exact NatMap.ext fun s => (BijAt.iso e _).1
      (congrArg (fun f => NatMap.app f s) v)

theorem truncation_bijective (x : (theta n).Obj) :
    BijAt (truncation e).out ((Reduction.top n).i.obj x) :=
  (BijAt.iso (e.pull (Reduction.top n).r) _).seq (bijective (Reduction.inclusion n) K x)

/-- This applies to every pair of lower shapes, so in particular to
the boundary shape and generating globe of each lower attachment. -/
theorem Dense.raised_faces (h : P.Dense) (z w : (theta n).Obj) :
    P.raised.ForFaces ((Reduction.top n).i.obj z) ((Reduction.top n).i.obj w) := by
  refine ⟨fun A => Reduction.raise_strict (h.strict A),raised_full h,raised_faithful h,?_⟩
  intro N k
  obtain ⟨X,⟨r⟩⟩ := h.presents _ ((Reduction.strictBelow (N := N)).mp fun x _ => k x)
  exact ⟨truncation r.symm,truncation_bijective r.symm z,truncation_bijective r.symm w⟩

end Tests
end
end WeakUnits.StrictTower
