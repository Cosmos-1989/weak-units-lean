module
public import Geometry.SmallSpaceFibrations

@[expose] public section

/-! # Reading Mathlib horn lifts as partial maps over arbitrary bases -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}
open SSet SSet.modelCategoryQuillen WeakUnits.Geometry.Small
open scoped Simplicial
open Pasting (PartialMap full)
variable {X Y : Pasting.Simp} {n k : ℕ} {i : Fin (n+1)}

theorem decode_encode (a : Pasting.Arrow k n) : decode (encode a) = a :=
  operator_simplexHom _

def hornMap (a : PartialMap (Pasting.Horn.horn n i.val) X) :
    (Λ[n,i] : SSet.{0}) ⟶ diagram X where
  app _ := ↾fun s => a.val (decode s.val) ((horn_iff _).mp s.property)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro s
    exact a.natural (operator f.unop) (decode s.val) ((horn_iff _).mp s.property)

theorem fills {p : Pasting.Map X Y} (h : Fibration (arrow p)) :
    Pasting.Horn.Fills p := by
  rintro (_|n) j hj k
  · exact (Nat.lt_irrefl _ hj).elim
  let i : Fin (n+2) := ⟨j,Nat.lt_succ_of_le k⟩
  intro a b e
  have s : CommSq (hornMap (i := i) a) (Λ[n+1,i]).ι (arrow p) (onSimplex b) :=
    ⟨SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      Pasting.val_eq e (decode z.val) ((horn_iff _).mp z.property)⟩
  refine ⟨whole s.lift,PartialMap.ext ?_,PartialMap.ext ?_⟩
  · intro m t ht
    have q : encode t ∈ (Λ[n+1,i]).obj (op ⦋m⦌) :=
      (horn_iff _).mpr (Eq.mpr (congrArg (@(Pasting.Horn.horn (n+1) j).has m) (decode_encode t)) ht)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_left (op ⦋m⦌))
      ⟨encode t,q⟩).trans (a.val_eq _ ht (decode_encode _))
  intro m t ht
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right (op ⦋m⦌))
    (encode t)).trans (b.val_eq _ ht (decode_encode _))

theorem read_horn {p : K ⟶ L} (h : Fibration p) : Pasting.Horn.Fills (extract p) := by
  obtain ⟨X,rfl⟩ := ranges K
  obtain ⟨Y,rfl⟩ := ranges L
  apply fills
  exact (homEquiv X Y).apply_symm_apply p ▸ h

end
end WeakUnits.Geometry.SingleSite
