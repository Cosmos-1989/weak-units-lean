module
public import Geometry.TopologicalLoops

@[expose] public section

/-! # A covering that records the action of holonomy on a discrete fibre -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
namespace Tagged
variable {T : Type}

structure Tag (T : Type) where
  val : T

instance topology (T : Type) : TopologicalSpace (Tag T) := ⊥
instance discreteTag (T : Type) : DiscreteTopology (Tag T) := ⟨rfl⟩

abbrev GroupOf (T : Type) := Equiv.Perm T

instance tagAction (T : Type) : MulAction (GroupOf T) (Tag T) where
  smul g t := ⟨g t.val⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev Total (T : Type) := Profile (GroupOf T) × Tag T
abbrev Bundle (T : Type) := Quotient (MulAction.orbitRel (GroupOf T) (Total T))

def send : Total T → Bundle T := Quotient.mk _

theorem quotient : IsQuotientCoveringMap (send (T := T)) (GroupOf T) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := (continuous_const_smul g |>.comp continuous_fst).prodMk
    ((continuous_of_discreteTopology (f := fun t : Tag T => g • t)).comp continuous_snd)
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint z := by
    obtain ⟨U,v,u⟩ := separated.disjoint z.1
    refine ⟨Prod.fst ⁻¹' U,continuous_fst.continuousAt.preimage_mem_nhds v,?_⟩
    rintro g ⟨_,⟨a,t,rfl⟩,l⟩
    exact u g ⟨_,⟨a.1,t,rfl⟩,l⟩

def forget : Bundle T → Orbit (GroupOf T) :=
  Quotient.lift (fun z : Total T => proj z.1) (by
    rintro a b ⟨g,rfl⟩
    exact separated.map_smul g)

theorem tags {a b : T} {g : GroupOf T} :
    send (mark g,⟨a⟩) = send (mark 1,⟨b⟩) ↔ a = g b := by
  constructor
  · intro e
    obtain ⟨h,s⟩ := quotient.apply_eq_iff_mem_orbit.mp e
    have t : h • mark (1 : GroupOf T) = mark g := congrArg Prod.fst s
    have k : h b = a := congrArg (fun z => z.2.val) s
    rw [mark_one] at t
    exact k.symm.trans (congrArg (fun j : GroupOf T => j b) (mark_injective t))
  rintro rfl
  rw [← mark_one g]
  exact quotient.map_smul g (e := (mark 1,⟨b⟩))

end Tagged
end
end WeakUnits.Geometry.Holonomy
