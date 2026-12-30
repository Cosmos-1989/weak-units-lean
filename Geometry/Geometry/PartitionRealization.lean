module
public import Geometry.Adjunction
public import WeakUnits.PartitionCoproduct
public import Mathlib.Topology.Category.TopCat.Limits.Products

@[expose] public section

/-! # Geometric realization of simplicial partitions as topological disjoint unions -/
namespace WeakUnits.Geometry.Disjoint
open CategoryTheory Limits
open Pasting (Simp Map Partition)
open Pasting.Partition (Disjoint)
noncomputable section
variable {I : Type} {E : I → Simp} {K : Simp} {u : ∀ i, Map (E i) K}
    (c : Disjoint u)
def cofan (u : ∀ i, Map (E i) K) : Cofan (fun i => space (E i)) :=
  Cofan.mk (space K) (fun i => realize (u i))

def geometricColimit (c : Disjoint u) : IsColimit (cofan u) := by
  refine Cofan.IsColimit.mk _ (fun s => adj K s.pt
    (Partition.desc c (fun i => (adj (E i) s.pt).symm (s.inj i)))) ?_ ?_
  · intro s i
    change realize (u i) ≫ _ = _
    rw [← adj_pre]
    have e : (u i).thenMap (Partition.desc c (fun i => (adj (E i) s.pt).symm (s.inj i))) =
        (adj (E i) s.pt).symm (s.inj i) :=
      Pasting.Map.ext fun x => Partition.join_eq c (fun j => (adj (E j) s.pt).symm (s.inj j)) i x
    rw [e,Equiv.apply_symm_apply]
  · intro s f h
    apply (adj K s.pt).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Pasting.Map.ext
    intro m x
    obtain ⟨i,t,rfl⟩ := Partition.onto c x
    have e : (u i).thenMap ((adj K s.pt).symm f) = (adj (E i) s.pt).symm (s.inj i) := by
      apply (adj (E i) s.pt).injective
      erw [adj_pre,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h i
    exact (congrArg (fun p => Pasting.Map.app p t) e).trans (Partition.join_eq c (fun j => (adj (E j) s.pt).symm (s.inj j)) i t).symm

def homeomorphism (c : Disjoint u) : (Σ i, space (E i)) ≃ₜ space K :=
  TopCat.homeoOfIso ((TopCat.sigmaCofanIsColimit (fun i => space (E i))).coconePointUniqueUpToIso
    (geometricColimit c))

theorem homeomorphism_apply (i : I) (x : space (E i)) :
    homeomorphism c ⟨i,x⟩ = realize (u i) x := rfl

end
end WeakUnits.Geometry.Disjoint
