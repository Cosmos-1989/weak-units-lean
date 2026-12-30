module
public import Geometry.GeneralFactorization
public import Geometry.ProductIsomorphisms

@[expose] public section

/-! # Marking a product and detecting its inverted edges one variable at a time -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
def boxes (W : X _⦋1⦌ → Prop) (V : Y _⦋1⦌ → Prop) (a : (X ⊗ Y) _⦋1⦌) : Prop :=
  W a.1 ∧ V a.2

def Reflexive (W : X _⦋1⦌ → Prop) : Prop := ∀ x : X _⦋0⦌, W (X.σ 0 x)

open CartesianMonoidalCategory in
theorem product_quasi (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (X ⊗ Y).Quasicategory where
  hornFilling' _ _ p h k := by
    obtain ⟨f,a⟩ := Quasicategory.hornFilling h k (p ≫ fst X Y)
    obtain ⟨g,b⟩ := Quasicategory.hornFilling h k (p ≫ snd X Y)
    refine ⟨lift f g, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc,lift_fst,a]
    rw [Category.assoc,lift_snd,b]

theorem sections (w : Reflexive W) (v : Reflexive V) (f : X ⊗ Y ⟶ T) :
    Inverts (boxes W V) f ↔
      (∀ e, W e → ∀ y, IsoEdge (X := T) (f.app _ (e,Y.σ 0 y))) ∧
      (∀ d, V d → ∀ x, IsoEdge (X := T) (f.app _ (X.σ 0 x,d))) := by
  refine ⟨fun h => ⟨fun e a y => h (e,Y.σ 0 y) ⟨a,v y⟩,
    fun d b x => h (X.σ 0 x,d) ⟨w x,b⟩⟩,?_⟩
  rintro ⟨l,r⟩ ⟨e,d⟩ ⟨a,b⟩
  exact mixed_edge f e d (l e a) (r d b)

theorem constant_one (x : X _⦋0⦌) :
    (SimplicialHo.pointIn x).app (op ⦋1⦌) PUnit.unit = X.σ 0 x := by
  have e : (SimplicialHo.pointIn x).app _ PUnit.unit = x :=
    (SSet.unitHomEquiv X).apply_symm_apply x
  have d := SSet.σ_naturality_apply (n := 0) (SimplicialHo.pointIn x) 0 PUnit.unit
  rw [e] at d
  exact d

theorem box_iso {e : X _⦋1⦌} {d : Y _⦋1⦌}
    (a : IsoEdge (X := X) e) (b : IsoEdge (X := Y) d) :
    IsoEdge (X := X ⊗ Y) (e,d) := by
  refine mixed_edge (𝟙 (X ⊗ Y)) e d ?_ ?_
  · intro y
    change IsoEdge (X := X ⊗ Y) (e,Y.σ 0 y)
    rw [← constant_one y]
    exact a.map ((ρ_ X).inv ≫ X ◁ SimplicialHo.pointIn y)
  intro x
  change IsoEdge (X := X ⊗ Y) (X.σ 0 x,d)
  rw [← constant_one x]
  exact b.map ((λ_ Y).inv ≫ SimplicialHo.pointIn x ▷ Y)

theorem Inverts.product (h : Inverts W i) (k : Inverts V j) :
    Inverts (boxes W V) (i ⊗ₘ j) :=
  fun e a => box_iso (h e.1 a.1) (k e.2 a.2)

end
end WeakUnits.Geometry.Joyal.Marked
