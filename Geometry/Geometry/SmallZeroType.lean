module
public import Geometry.SmallLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Zero types by the canonical map to the discrete set of components -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

theorem source (x : K _⦋1⦌) :
    (fromSet K).act (Pasting.Cylinder.const 0 0) x = K.δ 1 x := by
  change _ = K.map (SimplexCategory.δ 1).op x
  rw [SimplexCategory.δ_one_eq_const]
  rfl

theorem target (x : K _⦋1⦌) :
    (fromSet K).act (Pasting.Cylinder.const 1 0) x = K.δ 0 x := by
  change _ = K.map (SimplexCategory.δ 0).op x
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem edges (x y : K _⦋0⦌) :
    (fromSet K).edges.edge x y ↔ π₀Rel (X := K) x y := by
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨Edge.mk z ((source z).symm.trans a) ((target z).symm.trans b)⟩
  rintro ⟨e⟩
  exact ⟨e.edge,(source e.edge).trans e.src_eq,(target e.edge).trans e.tgt_eq⟩

def components (K : SSet.{0}) : (fromSet K).components ≃ π₀ K where
  toFun := Quotient.lift (fun x => π₀.mk (X := K) x) (by
    intro x y h
    change WeakUnits.Components.Path _ x y at h
    induction h with
    | step e => exact π₀.sound ((edges (K := K) _ _).mp e).some
    | rev _ a => exact a.symm
    | concat _ _ a b => exact a.trans b)
  invFun := π₀.lift (fromSet K).cls (fun _ _ e =>
    Quotient.sound (WeakUnits.Components.Path.step ((edges (K := K) _ _).mpr ⟨e⟩)))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := π₀.rec (fun _ => rfl) x

abbrev discrete (D : Type) : SSet.{0} := (Functor.const _).obj D

def projection (K : SSet.{0}) : K ⟶ discrete (π₀ K) :=
  rebuild ((fromSet K).quotient.thenMap (Pasting.onDiscrete (components K)))

theorem projection_vertex (x : K _⦋0⦌) :
    (projection K).app (op ⦋0⦌) x = π₀.mk (X := K) x :=
  congrArg (components K) ((fromSet K).quotient_zero x)

def ZeroType (K : SSet.{0}) : Prop := Trivial (projection K)

theorem zero_iff (K : SSet.{0}) : ZeroType K ↔ Pasting.Truncated (fromSet K) := by
  rw [ZeroType,trivial_iff]
  let p := Pasting.onDiscrete (components K)
  change Pasting.TrivialFibration ((fromSet K).quotient.thenMap p) ↔ _
  exact ⟨fun h => Pasting.TrivialFibration.cancel h (fun _ => (components K).injective),
    fun h => Pasting.TrivialFibration.seq h (Pasting.TrivialFibration.of_bijective (p := p)
      (fun _ => (components K).injective) (fun _ => (components K).surjective))⟩

end Small
end
end WeakUnits.Geometry
