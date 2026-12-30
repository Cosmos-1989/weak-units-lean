module
public import Geometry.ProductMarkings

@[expose] public section

/-! # Separate inversion in a product and the full quasicategory of inverting diagrams -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
theorem evaluate_at (f : X ⊗ Y ⟶ T) (e : X _⦋1⦌) (y : Y _⦋0⦌) :
    (evaluate T y).app _ ((transpose f).app _ e) = f.app _ (e,Y.σ 0 y) := by
  have d := congrArg (fun t : X ⊗ Y ⟶ T => t.app (op ⦋1⦌) (e,Y.σ 0 y))
    (untranspose_back f)
  dsimp only at d
  rw [untranspose,uncurry_eq] at d
  change ((ihom.ev Y).app T).app _ ((SimplicialHo.pointIn y).app _ PUnit.unit,
    (transpose f).app _ e) = _
  rw [constant_one]
  exact d

theorem transpose_test [T.Quasicategory] (f : X ⊗ Y ⟶ T) :
    Inverts W (transpose f) ↔ ∀ e, W e → ∀ y, IsoEdge (X := T) (f.app _ (e,Y.σ 0 y)) := by
  simp only [Inverts,pointwise,evaluate_at]

theorem exchange_transpose (f : X ⊗ Y ⟶ T) :
    exchangeDiagrams (transpose f) = transpose ((β_ Y X).hom ≫ f) := by
  unfold exchangeDiagrams transpose
  rw [uncurry_curry]

theorem curried [T.Quasicategory] (w : Reflexive W) (v : Reflexive V) (f : X ⊗ Y ⟶ T) :
    Inverts (boxes W V) f ↔ Inverts W (transpose f) ∧
      Inverts V (exchangeDiagrams (transpose f)) := by
  rw [sections w v,exchange_transpose,transpose_test,transpose_test]
  rfl

theorem lift_inverts [T.Quasicategory] (f : X ⟶ inverting V T) :
    Inverts W (f ≫ inclusion V T) ↔ Inverts W f :=
  ⟨fun h e a => Image.full_iso _ (h e a),fun h => h.post _⟩

theorem factors_box [T.Quasicategory] (w : Reflexive W) (v : Reflexive V) (f : X ⊗ Y ⟶ T) :
    Inverts (boxes W V) f ↔
      ∃ g : X ⟶ inverting V T, g ≫ inclusion V T = transpose f ∧ Inverts W g := by
  rw [curried w v,← factors_iff]
  constructor
  · rintro ⟨h,g,r⟩
    exact ⟨g,r,(lift_inverts _).mp (by rw [r]; exact h)⟩
  rintro ⟨g,r,h⟩
  exact ⟨r ▸ h.post (inclusion V T),g,r⟩

end
end WeakUnits.Geometry.Joyal.Marked
