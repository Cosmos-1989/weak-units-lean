module
public import Geometry.ThinCategories
public import WeakUnits.TableDichotomy
public import WeakUnits.UniqueWireDiagrams

@[expose] public section

/-! # Realized nerves of the full table orders in Lemmas 10.1 and 10.4 -/

namespace WeakUnits.Cells.Plane.Tiling
open Wiring.Address Ports
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}

open Geometry Geometry.Subdivision

/-- A refinement operator gives the two natural transformations from the
identity and a constant functor. Realize the nerve of the given order. -/
theorem contractible_of_centred (A : Type) [PartialOrder A]
    (h : Centred (fun a b : A => a ≤ b)) :
    ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve A)) := by
  let I : CutMaps.Thin := ⟨A, (· ≤ ·), le_refl, le_trans⟩
  obtain ⟨b, f, j, m, _, _⟩ := h.operator le_refl le_trans le_antisymm
  let F : CutMaps.Map I I := ⟨f, fun h => m _ _ h⟩
  have c : WeakUnits.Join.Contracts I :=
    ⟨b, .join (.up (g := F) (fun a => (j a).1)) (.reverse (.up (fun a => (j a).2)))⟩
  have : ContractibleSpace (realization I) := realized_contractible (WeakUnits.Join.Nerves.direct c)
  exact (homeomorphism I).symm.contractibleSpace

abbrev tableOrder (D : Widths U) (x : Tile G) : PartialOrder (Table x) where
  le := Refines
  le_refl := (order D x).1
  le_trans := (order D x).2.1
  le_antisymm := (order D x).2.2

/-- Lemma 10.1. In the connected case the inclusion of strings is an
order isomorphism. In the disconnected case the entire nerve contracts. -/
theorem horizontal_space (D : Widths U) (x : Tile G) :
    ∃ t : PartialOrder (Table x), t.le = Refines ∧
      ∃ m P, Draw D x (roots D x) m P ∧
        (∀ n Q, Draw D x (roots D x) n Q → n = m ∧ Q = P) ∧
        (¬ Reachable P → ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Table x)))) ∧
        (Reachable P →
          Function.Bijective (asTable (x := x)) ∧
            ∀ a b : StringOf x, asTable a ≤ asTable b ↔ ColumnRefines a b) := by
  let _ := tableOrder D x
  obtain ⟨m, P, d, u⟩ := wire_graph D x
  obtain ⟨i, r, h, k⟩ := horizontal D x
  refine ⟨tableOrder D x, rfl, m, P, d, u, ?_, fun e => ⟨⟨i, h.mp ((no_seam d).mp e)⟩, r⟩⟩
  intro e
  apply contractible_of_centred
  by_contra n
  exact e ((no_seam d).mpr (fun l r f => n (k l r f)))

/-- Lemma 10.4. This includes disconnected words as well. -/
theorem small_space (D : Widths U) (x : Tile G)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    ∃ t : PartialOrder (Table x), t.le = Refines ∧
      ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Table x))) := by
  let _ := tableOrder D x
  exact ⟨tableOrder D x, rfl, contractible_of_centred _ (small_joins D x a v)⟩

end WeakUnits.Cells.Plane.Tiling
