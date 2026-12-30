module
public import Geometry.ExtractTupleFamily

@[expose] public section

/-! # The internal diagram object represents the same functor as constant-boundary simplices -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
theorem invertible (K : SSet.{1}) (x : Vertices X m) : IsIso (extract K x) := by
  apply isIso_of_yoneda_map_bijective
  intro P
  constructor
  · intro p q h
    have t := congrArg read h
    dsimp only at t
    rw [read_extract,read_extract] at t
    exact (classified P _).injective (Subtype.ext (expand_injective t))
  · intro p
    let g := curry ((cross K P m).inv ≫ read p)
    have e : expand g = read p := expand_onto _
    have h : Fixed (tuple K x) g := by
      rw [fixed_iff,e]
      exact (evaluate_fixed x).pre (uncurry p)
    refine ⟨classifying h,read_injective ?_⟩
    dsimp only
    rw [read_extract,evaluate_classifying,e]

theorem expand_post (p : Δ[m] ⊗ P ⟶ diagrams K X) (f : X ⟶ Y) :
    expand (p ≫ (ihom K).map f) = expand p ≫ f := by
  rw [expand,expand,uncurry_natural_right,Category.assoc]

theorem read_post (p : P ⟶ diagrams K (Maps x)) (f : X ⟶ Y) (e : images f x = y) :
    read (p ≫ (ihom K).map (sendMaps f x y e)) = read p ≫ f := by
  rw [read,read,uncurry_natural_right,MonoidalCategory.whiskerLeft_comp,
    Category.assoc,evaluate_send,Category.assoc]

end
end WeakUnits.Geometry.Rectangular.Parameters
