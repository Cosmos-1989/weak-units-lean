module
public import Geometry.TransportByComponents
public import Geometry.PresheafCylinderIso

@[expose] public section

/-! # Components and single paths on the standard simplicial tensor -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Cylinders (interval endpoint standard varying)
variable {I : Theta.Cat} {F G : Full I} {a b : F ⟶ G}

/-- A single homotopy, natural over the site, with fixed ends. -/
def SinglePath (a b : F ⟶ G) : Prop :=
  ∃ d : interval F ⟶ G, endpoint F 0 ≫ d = a ∧ endpoint F 1 ≫ d = b

namespace SinglePath

def comparison (F : Full I) : Vertical.cylinder F ≅ interval F :=
  standard (read F) ≪≫ varying (recover F)

theorem at_end (F : Full I) (i : Fin 2) :
    Vertical.endpoint F i ≫ (comparison F).hom = endpoint F i :=
  read_injective rfl

theorem of_component (k : Fibrant G) (e : component a = component b) :
    SinglePath a b := by
  obtain ⟨p,h,t⟩ := Transport.path k e
  refine ⟨(comparison F).inv ≫ p,?_,?_⟩
  · rw [← at_end,Category.assoc,Iso.hom_inv_id_assoc,h]
  rw [← at_end,Category.assoc,Iso.hom_inv_id_assoc,t]

theorem same_component (d : SinglePath a b) : component a = component b := by
  obtain ⟨p,rfl,rfl⟩ := d
  rw [← at_end,← at_end,Category.assoc,Category.assoc]
  apply same.mpr
  apply Quotient.sound
  exact Components.Path.step ⟨readMap ((comparison F).hom ≫ p),rfl,rfl⟩

theorem iff_component (k : Fibrant G) :
    SinglePath a b ↔ component a = component b :=
  ⟨same_component,of_component k⟩

end SinglePath

end
end WeakUnits.Geometry.Sites
