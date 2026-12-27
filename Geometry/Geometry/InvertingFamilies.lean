module
public import Geometry.InvertingDiagrams

@[expose] public section

/-! # The inverting subspace represents exactly the marked families -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

theorem through_iff (a : K ⟶ Mapping (ordinary C) H) :
    Accepts (represent _ _ K a) ↔ ∃ b : K ⟶ Inverting C H, b ≫ forgetMarks C H = a := by
  rw [accepts_iff]
  constructor
  · intro h
    refine ⟨Large.outOf (land (raw a) h),?_⟩
    unfold forgetMarks
    rw [← Category.assoc]
    change (a ≫ (plainMaps C H).inv) ≫ (plainMaps C H).hom = a
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rintro ⟨b,rfl⟩
  unfold raw forgetMarks
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact fun x => (Large.back b |>.app x).property

def accept (a : K ⟶ Inverting C H) : tensor (ordinary C) K ⟶ H :=
  represent _ _ K (a ≫ forgetMarks C H)

theorem accepts (a : K ⟶ Inverting C H) : Accepts (accept a) :=
  (through_iff _).mpr ⟨a,rfl⟩

theorem accept_injective : Function.Injective (accept (C := C) (H := H) (K := K)) :=
  fun _ _ h => (cancel_mono _).mp ((represent _ _ _).injective h)

theorem range_accept (f : tensor (ordinary C) K ⟶ H) :
    Accepts f ↔ ∃ a : K ⟶ Inverting C H, accept a = f := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := (through_iff ((represent _ _ K).symm f)).mp
      (by rw [Equiv.apply_symm_apply]; exact h)
    exact ⟨a,by rw [accept,e,Equiv.apply_symm_apply]⟩
  rintro ⟨a,rfl⟩
  exact accepts a

def families (C : Relative.{1,0}) (H : Diagram.{1}) (K : SSet.{1}) :
    (K ⟶ Inverting C H) ≃ {f : tensor (ordinary C) K ⟶ H // Accepts f} :=
  Equiv.ofBijective (fun a => ⟨accept a,accepts a⟩)
    ⟨fun _ _ h => accept_injective (congrArg Subtype.val h),fun f =>
      let ⟨a,e⟩ := (range_accept f.val).mp f.property
      ⟨a,Subtype.ext e⟩⟩

theorem parameter (a : K ⟶ Inverting C H) (j : L ⟶ K) :
    accept (j ≫ a) = tensorMap (𝟙 _) j ≫ accept a :=
  represent_parameter _ _

end
end WeakUnits.Geometry.Localization
