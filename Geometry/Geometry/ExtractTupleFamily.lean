module
public import Geometry.ConstantTupleParameters

@[expose] public section

/-! # Classifying fixed-boundary maps by simplicial families of maps -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
theorem expand_injective :
    Function.Injective (expand (P := P) (K := K) (m := m) (X := X)) :=
  fun _ _ h => uncurry_injective ((cancel_epi (cross K P m).hom).mp h)

theorem expand_onto (f : Δ[m] ⊗ (K ⊗ P) ⟶ X) :
    expand (curry ((cross K P m).inv ≫ f)) = f := by
  rw [expand,uncurry_curry,Iso.hom_inv_id_assoc]

theorem expand_pre (f : Δ[m] ⊗ P ⟶ diagrams K X) (p : Q ⟶ P) :
    expand (Δ[m] ◁ p ≫ f) = Δ[m] ◁ (K ◁ p) ≫ expand f := by
  rw [expand,uncurry_natural_left]
  rfl

def read (f : P ⟶ diagrams K (Maps x)) :=
  Δ[m] ◁ uncurry f ≫ evaluateSimplex x

theorem read_injective :
    Function.Injective (read (P := P) (K := K) (x := x)) :=
  fun _ _ h => uncurry_injective ((classified _ x).injective (Subtype.ext h))

def extract (K : SSet.{1}) (x : Vertices X m) : Maps (tuple K x) ⟶ diagrams K (Maps x) :=
  curry (classifying ((fixed_iff _).mp (evaluate_fixed (tuple K x))))

theorem read_extract (f : P ⟶ Maps (tuple K x)) :
    read (f ≫ extract K x) = expand (Δ[m] ◁ f ≫ evaluateSimplex (tuple K x)) := by
  rw [read,extract,uncurry_natural_left,uncurry_curry,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,evaluate_classifying,expand_pre]

end
end WeakUnits.Geometry.Rectangular.Parameters
