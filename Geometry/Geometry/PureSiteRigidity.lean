module
public import Geometry.BinaryShapeSquares
public import Geometry.IsoOfPreimage

@[expose] public section

/-! # The pure site is skeletal and has no nonidentity automorphisms -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

theorem rigid {X Y : Pos (arrows n)} (e : X ≅ Y) : X = Y ∧ HEq e.hom (𝟙 X) := by
  have f : Split (C := Theta.theta n) e.hom.val :=
    ⟨e.inv.val,congrArg Subtype.val e.inv_hom_id⟩
  have g : Split (C := Theta.theta n) e.inv.val :=
    ⟨e.hom.val,congrArg Subtype.val e.hom_inv_id⟩
  have h := thetaClosed n
  obtain ⟨k,r⟩ := h.rigid f (Nat.le_antisymm (h.lower f) (h.lower g))
  have t : X = Y := Subtype.ext k
  subst Y
  exact ⟨rfl,heq_of_eq (Subtype.ext (eq_of_heq r))⟩

def domain (X : Pos (arrows n)) : Subfunctor (CategoryTheory.yoneda.obj X) :=
  Inert.face (PureSite.union (some X))

theorem membership {X Y : Pos (arrows n)} (f : Y ⟶ X) :
    f ∈ (domain X).obj (op Y) ↔
      f ∈ (Inert.face ((PureSite.system n).core (some X))).obj (op Y) ∨ low n (some Y) :=
  PureSite.membership (x := some Y) (y := some X) f (fun h => nomatch h)

theorem preimage_domain {X Y : Pos (arrows n)} (e : X ≅ Y) :
    (domain Y).preimage (CategoryTheory.yoneda.map e.hom) = domain X := by
  obtain ⟨rfl,h⟩ := rigid e
  rw [eq_of_heq h,CategoryTheory.Functor.map_id,Subfunctor.preimage_id]

end Gluing
end
end WeakUnits.Geometry.Sites
