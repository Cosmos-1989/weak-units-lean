module
public import Geometry.ExtendNatural

@[expose] public section

/-! # A full image criterion for a retraction with a natural transformation to the composite -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open SSet.HomotopyCategory (mk)

open Joyal.Prism (atPoint Good endAt)
variable {i : Y ⟶ X} {r : X ⟶ Y}

abbrev Essential (i : Y ⟶ X) : SSet.{u} := full (Range i)
abbrev incl (i : Y ⟶ X) : Essential i ⟶ X := (full (Range i)).ι
def into (i : Y ⟶ X) : Y ⟶ Essential i := fullLift (P := Range i) i (contains i)

theorem into_incl (i : Y ⟶ X) : into i ≫ incl i = i := rfl

/-- A specified inverse to the map onto the full essential image. -/
def FullImage (i : Y ⟶ X) (r : X ⟶ Y) := Pair (into i) (incl i ≫ r)

theorem good_on_image [X.Quasicategory] {p : Δ[1] ⊗ X ⟶ X} (h : Good (Δ[1] ◁ i ≫ p)) :
    Good (Δ[1] ◁ incl i ≫ p) := by
  intro x
  obtain ⟨y,l⟩ := full_at x
  rw [at_pre]
  apply (Linked.atPoint l p).mp
  rw [← at_pre]
  exact h y

theorem join [T.Quasicategory] {a b c : K ⟶ T} (l : Related a b) (q : Related b c) :
    Related a c := Same.related ⟨l.same.some ≪≫ q.same.some⟩

theorem recover [X.Quasicategory] [Y.Quasicategory]
    (p : Δ[1] ⊗ X ⟶ X) (a : Related (𝟙 X) (endAt X 0 ≫ p))
    (b : Related (endAt X 1 ≫ p) (r ≫ i)) (e : Good (Δ[1] ◁ i ≫ p))
    (t : Related (𝟙 Y) (i ≫ r)) : FullImage i r := by
  have h := Inv.related _ (good_on_image e)
  rw [← Category.assoc,← Category.assoc,Prism.end_map,Prism.end_map,Category.assoc,Category.assoc] at h
  have d := join (related_pre a (incl i)) (join h (related_pre b (incl i)))
  rw [Category.comp_id] at d
  refine ⟨⟨t,full_related ?_⟩,inferInstance,full_quasi _⟩
  exact d

theorem characterization [X.Quasicategory] [Y.Quasicategory]
    (p : Δ[1] ⊗ X ⟶ X) (a : Related (𝟙 X) (endAt X 0 ≫ p))
    (b : Related (endAt X 1 ≫ p) (r ≫ i)) (e : Good (Δ[1] ◁ i ≫ p))
    (x : X _⦋0⦌) : Range i x ↔ IsoEdge (X := X) (atPoint p x) := by
  constructor
  · rintro ⟨y,l⟩
    apply (l.atPoint p).mp
    rw [← at_pre]
    exact e y
  intro h
  have u : Good (Δ[1] ◁ pointIn x ≫ p) := by
    intro y
    rw [at_pre]
    cases y
    have d : (pointIn x).app _ PUnit.unit = x := (SSet.unitHomEquiv X).apply_symm_apply x
    rw [d]
    exact h
  have d := Inv.related _ u
  rw [← Category.assoc,← Category.assoc,Prism.end_map,Prism.end_map,Category.assoc,Category.assoc] at d
  have k := join (related_pre a (pointIn x)) (join d (related_pre b (pointIn x)))
  rw [Category.comp_id] at k
  have v := link k PUnit.unit
  have w : (pointIn x).app _ PUnit.unit = x := (SSet.unitHomEquiv X).apply_symm_apply x
  change Linked (X := X) ((pointIn x).app _ PUnit.unit)
    (i.app _ (r.app _ ((pointIn x).app _ PUnit.unit))) at v
  rw [w] at v
  exact ⟨r.app _ x,v.symm⟩

end Image
end
end WeakUnits.Geometry.Joyal
