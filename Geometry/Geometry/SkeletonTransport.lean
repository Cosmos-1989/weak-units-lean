module
public import Geometry.CoreMappingTests
public import Geometry.SphericalTargets
public import Geometry.SkeletonLabelling

@[expose] public section

/-! # Transport of the Segal and truncation tests along an isomorphism of diagrams -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

variable {F G : Full C}

theorem fibrant_iso (e : F ≅ G) (k : Fibrant F) : Fibrant G := by
  intro A B u m w a
  obtain ⟨p,h⟩ := k u m w (a ≫ e.inv)
  exact ⟨p ≫ e.hom,by rw [← Category.assoc,h,Category.assoc,e.inv_hom_id,Category.comp_id]⟩

theorem post_cancel (A : Full C) {u : F ⟶ G} {v : G ⟶ F} (e : u ≫ v = 𝟙 _) :
    post A u ≫ post A v = 𝟙 _ := by
  apply (represent A F _).injective
  have l := postcompose (𝟙 (Mapping A F)) u
  rw [Category.id_comp] at l
  rw [postcompose,l,Category.assoc,e,Category.comp_id]

def changeTarget (A : Full C) (e : F ≅ G) : Mapping A F ≅ Mapping A G where
  hom := post A e.hom
  inv := post A e.inv
  hom_inv_id := post_cancel _ e.hom_inv_id
  inv_hom_id := post_cancel _ e.inv_hom_id

theorem pre_iso {A B : Full C} (u : A ⟶ B) (e : F ≅ G) :
    pre u G = (changeTarget B e).inv ≫ pre u F ≫ (changeTarget A e).hom := by
  rw [Iso.eq_inv_comp]
  rfl

theorem trivial_comp {K L M : SSet.{0}} {u : K ⟶ L} {v : L ⟶ M}
    (l : Small.Trivial u) (r : Small.Trivial v) : Small.Trivial (u ≫ v) :=
  (Small.trivial_iff _).mpr (Pasting.TrivialFibration.seq
    ((Small.trivial_iff u).mp l) ((Small.trivial_iff v).mp r))

theorem local_iso (e : F ≅ G) (k : SegalSpace.Local S F) : SegalSpace.Local S G := by
  refine ⟨fibrant_iso e k.1,fun x => ?_⟩
  rw [pre_iso _ e]
  exact trivial_comp (Small.trivial_iso (changeTarget _ e).symm)
    (trivial_comp (k.2 x) (Small.trivial_iso (changeTarget _ e)))

theorem zero_iso {K L : SSet.{0}} (e : K ≅ L) (h : Small.ZeroType K) : Small.ZeroType L := by
  have t := Pasting.HEquiv.of_trivial ((Small.trivial_iff _).mp (Small.trivial_iso e.symm))
  have k := Small.zero_kan h
  have l : SSet.KanComplex L := Small.kan_iff.mpr
    (Pasting.KanFibration.domain
      (Pasting.TrivialFibration.kan ((Small.trivial_iff _).mp (Small.trivial_iso e.symm)))
      (Small.kan_iff.mp k))
  exact (Small.zero_iff _).mpr (Pasting.Truncated.pull (Small.kan_iff.mp l) t
    ((Small.zero_iff _).mp h))

end
end WeakUnits.Geometry.Sites.Skeleton
