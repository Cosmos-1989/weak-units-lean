module
public import Geometry.SmallLifting

@[expose] public section

/-! # Mapping the horn lifting property to Mathlib fibrations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
namespace Small
open SSet HomotopicalAlgebra SSet.modelCategoryQuillen
open Pasting (PartialMap KanFibration full)
variable {K L : SSet.{0}} {X Y : Pasting.Simp} {n : ℕ}

def whole (a : Δ[n] ⟶ diagram X) : PartialMap (full (Pasting.simplex n)) X where
  val {k} t _ := a.app (op ⦋k⦌) (encode t)
  natural {_ k} f t _ := ConcreteCategory.congr_hom (a.naturality (simplexHom f).op)
    (encode t : (Δ[n] : SSet) _⦋k⦌)

theorem fibration {p : Pasting.Map X Y} (h : KanFibration p) :
    Fibration (arrow p) := by
  apply (fibration_iff _).mpr
  intro _ _ _ t
  simp only [J,MorphismProperty.iSup_iff] at t
  obtain ⟨n,⟨j⟩⟩ := t
  constructor
  intro a b s
  have e : (onHorn a).post p = (whole b).restr (Pasting.Horn.includeHorn (n+1) j.val) :=
    Pasting.PartialMap.ext fun {k} u r =>
      ConcreteCategory.congr_hom (NatTrans.congr_app s.w (op ⦋k⦌))
        (⟨encode u,(horn_iff _).mpr r⟩ : (Λ[n+1,j] : SSet) _⦋k⦌)
  obtain ⟨q,l,r⟩ := Pasting.Horn.fills h (n+1) j.val (Nat.succ_pos n)
    (Nat.le_of_lt_succ j.isLt) (onHorn a) (whole b) e
  refine ⟨⟨onSimplex q,?_,?_⟩⟩
  · exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z =>
      (Pasting.val_eq l (decode z.val) ((horn_iff _).mp z.property)).trans
        (congrArg (a.app k) (Subtype.ext (encode_decode z.val)))
  exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z =>
    (Pasting.val_eq r (decode z) trivial).trans (congrArg (b.app k) (encode_decode z))

theorem fibration_of_read (a : K ⟶ L) (h : KanFibration (extract a)) :
    Fibration a := by
  obtain ⟨X,rfl⟩ := ranges K
  obtain ⟨Y,rfl⟩ := ranges L
  rw [← (homEquiv X Y).apply_symm_apply a]
  exact fibration h

end Small
end
end WeakUnits.Geometry
