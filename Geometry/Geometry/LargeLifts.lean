module
public import Geometry.LargeKan
public import WeakUnits.SmallWeakEquivalence

@[expose] public section

/-! # Lifting against all monomorphisms of Mathlib simplicial sets -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Large
open SSet SSet.modelCategoryQuillen
open Tamsamani Tamsamani.Transfer Rezk.Kan
universe u
variable {X Y : Space.{u} 0} {f : Tamsamani.Hom X Y} {K L : SSet.{u}}

def outOf (a : Tamsamani.Hom (large K) X) : K ⟶ nerve X where
  app _ := ↾fun x => a.app x
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := a.nat (p := ()) (q := ()) () (delta d.unop) x
    change a.app (p := ()) (K.map (simplex (delta d.unop)).op x) = _ at h
    rw [simplex_delta,Quiver.Hom.op_unop] at h
    exact h

def intoNerve (K : SSet.{u}) (X : Space.{u} 0) :
    Tamsamani.Hom (large K) X ≃ (K ⟶ nerve X) where
  toFun := outOf
  invFun g := back g
  left_inv _ := Tamsamani.Hom.ext fun _ => rfl
  right_inv _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

def part (U : K.Subcomplex) : Part (large K) where
  has {_p k} x := x ∈ U.obj (op ⦋k⦌)
  stable _ t _ h := U.map (simplex t).op h

theorem lifting (h : Trivial f) (U : K.Subcomplex) :
    HasLiftingProperty U.ι (induced f) := by
  constructor
  intro a b sq
  have t : (back a).comp f = (incl (part U)).comp (back b) := by
    apply Tamsamani.Hom.ext
    intro p k x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋k⦌)) x
  obtain ⟨g,l,r⟩ := all_lifts h (part U) (back a) (back b) t
  refine ⟨⟨outOf g,?_,?_⟩⟩
  · exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      app_eq (n := 0) (p := ()) (k := k.unop.len) l x
  exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    app_eq (n := 0) (p := ()) (k := k.unop.len) r x

theorem all_monos (h : Trivial f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (induced f) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact lifting h _

theorem fibration (h : Trivial f) : HomotopicalAlgebra.Fibration (induced f) :=
  (SSet.modelCategoryQuillen.fibration_iff _).mpr
    (MorphismProperty.antitone_rlp J_le_monomorphisms _ (all_monos h))

end Large
end
end WeakUnits.Geometry
