module
public import WeakUnits.DeletionTests

@[expose] public section

/-! # Elementary and labelled decompositions and the commuting square in the independent statement -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C : Cat} {S : Support C} {n : Nat} {X : SetPre (theta n)}

open Dimension Dimension.Quotients Collapse

theorem effective_iff :
    Effective X ↔ ReductionTest (Support.thetaSystem n) X := by
  refine ⟨reductions,?_⟩
  intro h x a t
  obtain ⟨y,p,b,u,_,v,e,_⟩ := h.2 a
  obtain ⟨rfl,f⟩ := (thetaClosed n).rigid u
    (Nat.le_antisymm ((thetaClosed n).lower u) (t p u b e))
  rw [eq_of_heq f,X.ident] at e
  subst b
  apply all_iff.mp
  intro g i hg
  have k (d) : degree X (X.res i a) ≤ d ↔ degree (yo x) i ≤ d :=
    ((atMost_iff _ hg d).symm.trans (h.1 a v i hg d)).trans
      (atMost_iff (X := yo x) i hg d)
  exact Nat.le_antisymm ((k _).mpr (Nat.le_refl _)) ((k _).mp (Nat.le_refl _))

theorem elementary (n : Nat) : DeletionTest (Support.thetaSystem n) := by
  refine ⟨fun p h => deletion_chain (split_sequence h),?_,?_⟩
  · intro X l x y a p b h k e
    exact deletion_chain (Quotients.realize (effective_iff.mpr l) h ((keeps_iff _).mp k) e)
  intro x y z g w i j p q h k ne
  have u := read_single h
  have v := read_single k
  obtain ⟨t,r,s,l,m,e⟩ := diamond u v h.1 h.2.1 k.1 k.2.1 ne
  have a := remains u j k.1 k.2.1 (fun a => ne ⟨a.1.symm,a.2.symm⟩)
  have b := remains v i h.1 h.2.1 ne
  exact ⟨t,r,s,single k.1 a l,single h.1 b m,e⟩

end WeakUnits.Theta.GlobularTest
