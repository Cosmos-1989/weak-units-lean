module
public import Geometry.CurriedMarkings

@[expose] public section

/-! # Computing a vertex of a curried simplicial family -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
open SimplicialHo (pointIn)

def sliceAt (x : X _⦋0⦌) (Y : SSet.{u}) : Y ⟶ X ⊗ Y :=
  (λ_ Y).inv ≫ pointIn x ▷ Y

theorem transpose_vertex (f : X ⊗ Y ⟶ T) (x : X _⦋0⦌) :
    (transpose f).app _ x = vertices Y T (sliceAt x Y ≫ f) := by
  suffices e : pointIn x ≫ transpose f = curry' (sliceAt x Y ≫ f) by
    rw [point_of_vertex,← point_name] at e
    exact (SSet.unitHomEquiv _).symm.injective e
  rw [transpose,← curry_natural_left,curry']
  rfl

theorem eval_one (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (sliceAt x Y).app _ (Y.σ 0 y) = (X.σ 0 x,Y.σ 0 y) := by
  change ((pointIn x).app _ PUnit.unit,Y.σ 0 y) = _
  rw [constant_one]

theorem pre_reflects [B.Quasicategory] (a : IsLocalization W i)
    (e : (diagrams A B) _⦋1⦌)
    (h : IsoEdge (X := diagrams X B) (((pre i).app B).app _ e)) :
    IsoEdge (X := diagrams A B) e := by
  obtain ⟨s,p⟩ := a.comparison B
  have d : IsoEdge (X := inverting W B) ((restrict a.arrows B).app _ e) :=
    Image.full_iso (P := selected W B) _ h
  exact (related_iff_isoEdge p.unit e).mpr (d.map s)

end
end WeakUnits.Geometry.Joyal.Marked
