module
public import Geometry.ClassifyingSpaces
public import WeakUnits.CellwiseSection
public import WeakUnits.PairedRealizations

@[expose] public section

/-! # Geometric comparisons for Theorem 1.2, Proposition 15.1 and Corollary 15.2 -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Tamsamani Rezk Rezk.Kan
open scoped Topology Topology.Homotopy
open scoped BigOperators

namespace Classifying
variable {X Y : Space.{1} 1} {f : Tamsamani.Hom X Y}

open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
open Tamsamani.Recursive.Essential (tupleSets)
open Theta.Positive.Rect.Direct (models)
open Cells

theorem both {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    (d : LocalizedInverses F G) : Comparison (nerveMap F) ∧ Comparison (nerveMap G) :=
  ⟨of_resolved d.forward,of_resolved d.backward⟩

/-- The two functors of the intrinsic strict and complete theta models. -/
theorem theorem_1_2 :
    LocalizedInverses Algebraic.realize Algebraic.choose ∧
    Comparison (nerveMap Algebraic.realize) ∧ Comparison (nerveMap Algebraic.choose) :=
  ⟨Algebraic.theorem_1_2,both Algebraic.theorem_1_2⟩

/-- The same pair works in every string degree and for both universal properties. -/
theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ VerticalEquivalence (nerveMap F) ∧
      VerticalEquivalence (nerveMap G) ∧ LocalizedInverses F G ∧
      Comparison (nerveMap F) ∧ Comparison (nerveMap G) := by
  obtain ⟨F,G,l,r,u,v,d⟩ := Tamsamani.proposition_15_1 n
  exact ⟨F,G,l,r,u,v,d,both d⟩

theorem corollary_15_2 :
    ∃ (F : RelFun Algebraic.source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) Algebraic.source),
      DiagramInverses F G ∧ LocalizedInverses F G ∧
      Comparison (nerveMap F) ∧ Comparison (nerveMap G) := by
  obtain ⟨F,G,h,d⟩ := Algebraic.corollary_pair
  exact ⟨F,G,h,d,both d⟩

end Classifying

end
end WeakUnits.Geometry
