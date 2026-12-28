module
public import Geometry.NerveComponents

@[expose] public section

/-! # Change of universe on components of simplicial sets -/

namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section

variable (K : SSet.{0})

abbrev upSet : SSet.{1} := K ⋙ uliftFunctor.{1,0}

def raiseComponent : π₀ K → π₀ (upSet K) :=
  π₀.lift (fun x => π₀.mk (X := upSet K) (ULift.up x)) fun _ _ e =>
    π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))

def lowerComponent : π₀ (upSet K) → π₀ K :=
  π₀.lift (fun x => π₀.mk (X := K) x.down) fun _ _ e =>
    π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))

def raiseComponents : π₀ K ≃ π₀ (upSet K) where
  toFun := raiseComponent K
  invFun := lowerComponent K
  left_inv := π₀.rec (fun _ => rfl)
  right_inv := π₀.rec (fun _ => rfl)

theorem raise_mk (x : K _⦋0⦌) :
    raiseComponents K (π₀.mk x) = π₀.mk (X := upSet K) (ULift.up x) := rfl

end
end WeakUnits.Geometry.Large
