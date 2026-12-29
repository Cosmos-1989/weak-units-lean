module
public import Geometry.SmallWeakMaps
public import Geometry.SmallKanFibrations
public import WeakUnits.KanMonos

@[expose] public section

/-! # Lifting against all acyclic inclusions implies the Mathlib horn condition -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
namespace Small
open SSet HomotopicalAlgebra SSet.modelCategoryQuillen
variable {K L M N : SSet.{0}}
abbrev Anodyne : MorphismProperty SSet.{0} :=
  MorphismProperty.monomorphisms SSet.{0} ⊓ weak

theorem anodyne {Z : Pasting.Simp} {U V : Pasting.Sub Z} (i : Pasting.Below U V)
    (w : Vertical.Anodyne (Pasting.inside U V)) : Anodyne (arrow i.embed) :=
  ⟨mono i,(weak_iff _).mpr (Pasting.KanTest.of_extension i.one (i.vertical w))⟩

theorem kan_of_lifting (p : M ⟶ N) (h : Anodyne.rlp p) :
    Pasting.KanFibration (extract p) := by
  intro Z U V i w a b e
  have l : HasLiftingProperty (arrow i.embed) p := h _ (anodyne i w)
  have sq : CommSq (targetEquiv _ M a.asMap) (arrow i.embed) p (targetEquiv _ N b.asMap) :=
    ⟨SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      Pasting.val_eq e x.val x.property⟩
  refine ⟨(extract sq.lift).onSub,Pasting.PartialMap.ext ?_,Pasting.PartialMap.ext ?_⟩
  · intro n x k
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋n⦌)) ⟨x,k⟩
  intro n x k
  exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋n⦌)) ⟨x,k⟩

theorem fibration_of_lifting (p : M ⟶ N) (h : Anodyne.rlp p) : Fibration p :=
  fibration_of_read p (kan_of_lifting p h)

theorem trivial_weak (p : M ⟶ N) (h : Trivial p) : weak p :=
  (weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Pasting.HEquiv.of_trivial ((trivial_iff p).mp h)))

end Small
end
end WeakUnits.Geometry
