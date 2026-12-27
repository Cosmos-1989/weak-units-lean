module
public import Geometry.SmallFamilies
public import Geometry.SmallKanComplex

@[expose] public section

/-! # Trivial fibrations via Mathlib monomorphisms and boundary inclusions -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

open SSet.modelCategoryQuillen
open Pasting (TrivialFibration PartialMap Below full)
variable {f : K ⟶ L}

abbrev Trivial : MorphismProperty SSet.{0} :=
  (MorphismProperty.monomorphisms SSet.{0}).rlp

def part (U : M.Subcomplex) : Pasting.Sub (fromSet M) where
  has {n} x := x ∈ U.obj (op ⦋n⦌)
  stable t _ h := U.map (simplexHom t).op h

theorem lift (h : TrivialFibration (extract f)) (U : M.Subcomplex) :
    HasLiftingProperty U.ι f := by
  constructor
  intro a b s
  let u : Below (part U) (full (fromSet M)) := fun _ _ => trivial
  let t : PartialMap (part U) (fromSet K) := Pasting.Map.onSub (U := part U) (extract a)
  have e : t.post (extract f) = (extract b).partial.restr u :=
    Pasting.PartialMap.ext fun {n} x k =>
      ConcreteCategory.congr_hom (NatTrans.congr_app s.w (op ⦋n⦌)) ⟨x,k⟩
  obtain ⟨q,l,r⟩ := h u t (extract b).partial e
  refine ⟨⟨rebuild q.global,?_,?_⟩⟩
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      Pasting.val_eq l x.val x.property
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    Pasting.val_eq r x trivial

theorem mono {U V : Pasting.Sub X} (i : Below U V) : Mono (arrow i.embed) :=
  (NatTrans.mono_iff_mono_app _).mpr fun n =>
    (mono_iff_injective _).mpr fun _ _ h => Subtype.ext
      (congrArg (fun x : V.toSimp.obj n.unop.len => x.val) h)

theorem trivial_iff (f : K ⟶ L) : Trivial f ↔ TrivialFibration (extract f) := by
  constructor
  · intro h X U V i a b e
    have l : HasLiftingProperty (arrow i.embed) f := h _ (mono i)
    have sq : CommSq (targetEquiv _ K a.asMap) (arrow i.embed) f (targetEquiv _ L b.asMap) :=
      ⟨SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
        Pasting.val_eq e x.val x.property⟩
    refine ⟨(extract sq.lift).onSub,Pasting.PartialMap.ext ?_,Pasting.PartialMap.ext ?_⟩
    · intro n x k
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋n⦌)) ⟨x,k⟩
    intro n x k
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋n⦌)) ⟨x,k⟩
  intro h
  rw [Trivial,SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact lift h _

theorem boundary_iff (f : K ⟶ L) : I.rlp f ↔ TrivialFibration (extract f) := by
  rw [← trivial_iff,Trivial,SSet.rlp_monomorphisms]

end Small
end
end WeakUnits.Geometry
