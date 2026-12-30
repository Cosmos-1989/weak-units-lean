module
public import Geometry.CliqueEvents
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # Compatible families are finite even for unspecified, possibly infinite alphabets -/
namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
open Rewriting.NamedRegions
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}
    {A : Signature P.Edge} (p : C.Two x y)
    (F : Fill A P.sig) (S : A.Box → (drawing p.val).Event → Prop)
variable {I : Set A.Box}

theorem finite_bound (h : F.Complete) (v : interprets p F S I) :
    I.Finite ∧ Nat.card I ≤ (planeBook P).top.count p.val := by
  obtain ⟨f,j,_⟩ := fits p F S h v
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f j),?_⟩
  rw [← card (planeBook P) p.val, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f j

theorem support_bound (v : interprets p F S I) :
    Nat.card (Occupied p S I) ≤ (planeBook P).top.count p.val := by
  rw [← card (planeBook P) p.val, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (occupy_injective p F S v)

theorem saturated (v : interprets p F S I) :
    Nat.card (Occupied p S I) = (planeBook P).top.count p.val ↔
      ∀ e : Events (planeBook P) p.val, ∃ a ∈ I, S a e.name := by
  have j := occupy_injective p F S v
  rw [← card (planeBook P) p.val, ← Nat.card_eq_fintype_card]
  constructor
  · intro eq e
    obtain ⟨⟨a,x,h⟩,rfl⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨j,eq⟩).2 e
    exact ⟨a,a.property,h⟩
  · intro h
    refine ((Nat.bijective_iff_injective_and_card _).mp ⟨j,?_⟩).2
    intro e
    obtain ⟨a,ha,t⟩ := h e
    exact ⟨⟨⟨a,ha⟩,e,t⟩,rfl⟩

end
end WeakUnits.Geometry.Occurrence.Plane
