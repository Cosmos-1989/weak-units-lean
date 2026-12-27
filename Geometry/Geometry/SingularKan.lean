module
public import Geometry.HornCharts

@[expose] public section

/-! # The singular simplicial set of every space is a Kan complex -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

open SSet Convexity
open scoped BigOperators

namespace HornGeometry
variable {n : ℕ} {i j : Fin (n+2)}

variable {B : TopCat.{u}} (h : (Λ[n+1, i] : SSet) ⟶ TopCat.toSSet.obj B)

theorem overlap {k : Fin (n+2)} (hj : j ≠ i) (hk : k ≠ i) (w : Point (n+1))
    (ej : w.weights j = 0) (ek : w.weights k = 0) :
    chart h hj w = chart h hk w := by
  obtain ⟨m,a,z,r,pos⟩ := supported w
  have miss (x : Fin (n+2)) (e : w.weights x = 0) : x ∉ Set.range a := by
    rintro ⟨t,rfl⟩
    exact pos t e
  have ha : member i a := ⟨j,hj,miss j ej⟩
  rw [← r,chart_on h ha hj (miss j ej),chart_on h ha hk (miss k ek)]

theorem extension :
    ∃ f : C(Point (n+1),B), ∀ (m : ℕ) (a : ⦋m⦌ ⟶ ⦋n+1⦌)
      (ha : member i a) (z : Point m), f (StdSimplex.map a z) = value h ha z := by
  let J := { j : Fin (n+2) // j ≠ i }
  let s (j : J) : Set (Point (n+1)) := {w | (collapse i w).weights j.val = 0}
  have hc (j : J) : IsClosed (s j) :=
    isClosed_eq ((StdSimplex.continuous_weights_apply ℝ j.val).comp (continuous_collapse i))
      continuous_const
  have cov (w : Point (n+1)) : ∃ j, w ∈ s j := by
    obtain ⟨j,hj,e⟩ := lands i w
    exact ⟨⟨j,hj⟩,e⟩
  obtain ⟨f,e⟩ := paste hc cov (fun j => (chart h j.property) ∘ collapse i)
    (fun j => ((chart h j.property).continuous.comp (continuous_collapse i)).continuousOn)
    (fun j k w => overlap h j.property k.property (collapse i w))
  refine ⟨f,?_⟩
  intro m a ha z
  obtain ⟨j,hj,v⟩ := ha
  have hz := (StdSimplex.mem_range_map_iff a (StdSimplex.map a z)).mp ⟨z,rfl⟩ j v
  have r := fixes hj hz
  have t : StdSimplex.map a z ∈ s ⟨j,hj⟩ := by
    change (collapse i _).weights j = 0
    rwa [r]
  rw [e _ _ t,Function.comp_apply,r]
  exact chart_on h ⟨j,hj,v⟩ hj v z

theorem fill :
    ∃ f : Δ[n+1] ⟶ TopCat.toSSet.obj B, Λ[n+1, i].ι ≫ f = h := by
  obtain ⟨g,e⟩ := extension h
  refine ⟨SSet.yonedaEquiv.symm ((B.toSSetObjEquiv (op ⦋n+1⦌)).symm g),?_⟩
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro z
  apply (B.toSSetObjEquiv _).injective
  ext x
  exact e _ (stdSimplex.objEquiv z.val) ((mem_horn_iff_notMem_range z.val i).mp z.property) x

open HomotopicalAlgebra Limits SSet.modelCategoryQuillen in
/-- Singular simplicial sets are Kan, for topological spaces in any universe. -/
theorem singularKan (B : TopCat.{u}) : KanComplex (TopCat.toSSet.obj B) := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨φ,hφ⟩ := fill t
  exact ⟨⟨{ l := φ, fac_left := hφ, fac_right := by subsingleton }⟩⟩

end HornGeometry

end
end WeakUnits.Geometry
