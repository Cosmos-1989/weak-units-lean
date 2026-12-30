module
public import Geometry.StrictHistoryOrders
public import WeakUnits.InternalTopFactors

@[expose] public section

/-! # The order of actual factorizations in the internal strict three-category -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

structure Factors (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T) where
  terms : List ((Globes.cells 3 3).obj P.T)
  valid : P.Factorization terms a

def factorMap (f : FactorsOf (P.top a)) : Factors P a :=
  ⟨f.terms.map P.pack₃,(P.factors_iff _).mpr ⟨f.terms,f.valid,rfl⟩⟩

theorem factorizations : Function.Bijective (factorMap P a) := by
  constructor
  · rintro ⟨l,h⟩ ⟨k,g⟩ e
    have t : l.map P.pack₃ = k.map P.pack₃ := congrArg Factors.terms e
    obtain rfl := List.map_injective_iff.mpr P.pack₃_inj t
    rfl
  · rintro ⟨l,h⟩
    obtain ⟨k,v,rfl⟩ := (P.factors_iff _).mp h
    exact ⟨⟨k,v⟩,rfl⟩

def basedFactors : Factors P a ≃ FactorsOf (P.top a) :=
  (Equiv.ofBijective _ (factorizations P a)).symm

theorem based_terms (u : Factors P a) :
    ((basedFactors P a) u).terms.map P.pack₃ = u.terms :=
  congrArg Factors.terms ((basedFactors P a).symm_apply_apply u)

instance : PartialOrder (Factors P a) :=
  PartialOrder.lift (basedFactors P a) (basedFactors P a).injective

def asBased : Factors P a ≃o FactorsOf (P.top a) where
  toEquiv := basedFactors P a
  map_rel_iff' := Iff.rfl

theorem strip_terms (u : Factors P a) :
    u.terms.map (fun x => (P.top x).val) = strip ((basedFactors P a) u).terms := by
  rw [← based_terms P a u,List.map_map]
  exact List.map_congr_left (fun t _ => (P.read_pack₃ t).1)

theorem refinement (u v : Factors P a) :
    u ≤ v ↔ Finer (Rewriting.model3 P.syntax₃) (P.top a).val
      (u.terms.map fun x => (P.top x).val) (v.terms.map fun x => (P.top x).val) := by
  rw [strip_terms,strip_terms]
  exact Iff.rfl

def theorem_3_2 (h : ¬ Globes.Internal.Old 3 P.k a) : Factors P a ≃o ChainsAt (P.top a) :=
  (asBased P a).trans (decomposition P a h)

theorem trivial_iff (h : ¬ Globes.Internal.Old 3 P.k a) (u : Factors P a) :
    u.terms = [a] ↔ (theorem_3_2 P a h u).flag.val = [] := by
  refine Iff.trans ?_ (single P a ((basedFactors P a) u))
  rw [← based_terms P a u]
  have k : [P.top a].map P.pack₃ = [a] := congrArg (fun t => [t]) (P.pack₃_read a)
  exact ⟨fun e => List.map_injective_iff.mpr P.pack₃_inj (e.trans k.symm),
    fun e => (congrArg (List.map P.pack₃) e).trans k⟩

end
end WeakUnits.Geometry.Subdivision.StrictHistories
