module
public import Geometry.FullFamilies

@[expose] public section

/-! # Strict isomorphisms on all simplex fibres of full inclusions -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
open Large (encode decode)
open Joyal.Prism (endAt)
open Joyal (full full_at fullLift fullLift_ι)
variable {P : X _⦋0⦌ → Prop} {v : Vertices (full P : SSet) m}

variable {K : SSet.{1}}

theorem evaluate_apply (f : X ⟶ Y) (x : Vertices X m) :
    Δ[m] ◁ applyMap f x ≫ evaluateSimplex (images f x) = evaluateSimplex x ≫ f :=
  evaluate_send f rfl

theorem cancel_full {r s : K ⟶ Maps v}
    (h : r ≫ applyMap (full P).ι v = s ≫ applyMap (full P).ι v) : r = s := by
  apply (classified K v).injective
  apply Subtype.ext
  change Δ[m] ◁ r ≫ evaluateSimplex v = Δ[m] ◁ s ≫ evaluateSimplex v
  apply (cancel_mono (full P).ι).mp
  rw [Category.assoc, Category.assoc, ← evaluate_apply, ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h]

def restrictFull (v : Vertices (full P : SSet) m) :
    Maps (images (full P).ι v) ⟶ Maps v :=
  classifying (evaluate_fixed (images (full P).ι v)).in_full

theorem restrict_apply (v : Vertices (full P : SSet) m) :
    restrictFull v ≫ applyMap (full P).ι v = 𝟙 _ := by
  apply (classified _ (images (full P).ι v)).injective
  apply Subtype.ext
  change Δ[m] ◁ (restrictFull v ≫ applyMap (full P).ι v) ≫
    evaluateSimplex (images (full P).ι v) = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluate_apply,
    ← Category.assoc, restrictFull, evaluate_classifying, Fixed.liftFull_ι]
  rfl

theorem apply_restrict (v : Vertices (full P : SSet) m) :
    applyMap (full P).ι v ≫ restrictFull v = 𝟙 _ := by
  apply cancel_full
  rw [Category.assoc, restrict_apply, Category.comp_id, Category.id_comp]

def fullTupleIso (v : Vertices (full P : SSet) m) :
    Maps v ≅ Maps (images (full P).ι v) where
  hom := applyMap (full P).ι v
  inv := restrictFull v
  hom_inv_id := apply_restrict v
  inv_hom_id := restrict_apply v

theorem full_maps (v : Vertices (full P : SSet) m) :
    IsIso (applyMap (full P).ι v) := (fullTupleIso v).isIso_hom

end
end WeakUnits.Geometry.Rectangular
