module
public import Geometry.LargeAdjunction
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # Vertical comparisons induce homotopy equivalences before resolution -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet
open scoped BigOperators

namespace Large
open Tamsamani Tamsamani.Transfer Rezk Rezk.Kan
open MonoidalCategory
variable {X Y Z : Space.{1} 0}
variable {A B : TopCat.{1}}

def universal (X : Space.{1} 0) := (adj X (space X)).symm (𝟙 _)

@[simp] theorem universal_eq (X : Space.{1} 0) :
    adj X (space X) (universal X) = 𝟙 _ := (adj _ _).apply_symm_apply _

theorem natural (f : Tamsamani.Hom X Y) :
    (universal X).comp (back (TopCat.toSSet.map (realize f))) =
      f.comp (universal Y) := by
  apply (adj _ _).injective
  rw [adj_post,adj_pre,universal_eq,universal_eq,Category.id_comp,Category.comp_id]

variable {f : Tamsamani.Hom X Y}

theorem top_inverse
    (h : ∀ B : TopCat.{1}, Invertible (Rezk.Kan.restrict f (singular B))) :
    ∃ g : space Y ⟶ space X,
      ContinuousMap.Homotopic (realize f ≫ g).hom (ContinuousMap.id (space X)) ∧
      ContinuousMap.Homotopic (g ≫ realize f).hom (ContinuousMap.id (space Y)) := by
  obtain ⟨s,l⟩ := restrict_surjective (h (space X)) (universal X)
  have t := l.post (back (TopCat.toSSet.map (realize f)))
  rw [natural] at t
  have r : Homotopic (universal Y) (s.comp (back (TopCat.toSSet.map (realize f)))) :=
    restrict_injective (h (space Y)) t
  have left := adj_homotopic l.symm
  have right := adj_homotopic r.symm
  rw [adj_pre,universal_eq] at left
  rw [adj_post,universal_eq] at right
  exact ⟨adj _ _ s,left,right⟩

def equivalenceOfMaps
    (h : ∀ B : TopCat.{1}, Invertible (Rezk.Kan.restrict f (singular B))) :
    ContinuousMap.HomotopyEquiv (space X) (space Y) :=
  ⟨(realize f).hom,(top_inverse h).choose.hom,
    (top_inverse h).choose_spec.1,(top_inverse h).choose_spec.2⟩

def equivalence (h : Trivial (compare f)) :
    ContinuousMap.HomotopyEquiv (space X) (space Y) :=
  equivalenceOfMaps fun B => invertible_restrict h (singular_fibrant B)

@[simp] theorem forward (h : Trivial (compare f)) :
    (equivalence h).toFun = (realize f).hom := rfl

end Large

end
end WeakUnits.Geometry
