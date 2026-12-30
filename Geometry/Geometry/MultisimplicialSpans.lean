module
public import Geometry.MultisimplicialProjection

@[expose] public section

/-! # A common span in the actual functor category on the product of simplex categories -/
namespace WeakUnits.Geometry.Multi.Resolution
open CategoryTheory Opposite
open scoped Simplicial
open Ordinary (Relative RelFun Change Zigzag)
open Localization.Wreath.Resolution (Family folded_families)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
def Common (A B : RelFun I (complete n)) :=
  ∃ (H : RelFun I (complete n)) (p : Change H A) (q : Change H B), Projects p ∧ Projects q

theorem from_sites (A B : RelFun I (Sites.foldedModels n)) (h : Zigzag A B) :
    Common (A.follow (sites_iso n).inverse) (B.follow (sites_iso n).inverse) := by
  obtain ⟨H,p,q,u,v⟩ := (folded_families A B).mp h
  exact ⟨H.follow (sites_iso n).inverse,applyTo p _,applyTo q _,inverse p u,inverse q v⟩

theorem criterion (A B : RelFun I (complete n)) : Zigzag A B ↔ Common A B := by
  constructor
  · intro h
    have t := from_sites _ _ (h.post (toSites n))
    have e (D : RelFun I (complete n)) :
        (D.follow (toSites n)).follow (sites_iso n).inverse = D :=
      congrArg D.follow (sites_iso n).forward_inv
    rwa [e A,e B] at t
  rintro ⟨_,p,q,_⟩
  exact .join (.rev (.step p)) (.step q)

theorem continuous {A B : RelFun I (complete n)} (p : Change A B) (k : Projects p) :
    ∀ x t, Fibrewise.Universal (SSet.toTop.map ((p.val x).hom.app t)).hom :=
  fun x t => Localization.Wreath.Resolution.universal (k x t)

end
end WeakUnits.Geometry.Multi.Resolution
