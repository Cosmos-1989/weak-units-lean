module
public import Geometry.ClassifyingPresentation

@[expose] public section

/-! # Strict relative localization property at every parameter monomorphism -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

open Strings (identification classifying push comparison)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

def test (C : Relative.{1,0}) [(weak C).IsMultiplicative] (H : Diagram.{1}) :
    Mapping (localized C) H ⟶ Inverting C H :=
  (raiseMaps (CSS.presentation C) H).inv ≫ Large.induced (MG.localizedPre (identities C) (read H))

theorem test_map (C : Relative.{1,0}) [(weak C).IsMultiplicative] (H : Diagram.{1}) :
    test C H ≫ forgetMarks C H = pre (localize C) H := rfl

theorem test_rlp (C : Relative.{1,0}) [(weak C).IsMultiplicative] (h : Complete H) :
    RLP (test C H) :=
  Large.all_monos (MG.compose_trivial
    (of_inverse (restrict (unit (CSS.presentation C)) (read H))
      (restrict (retract _) (read H)) rfl rfl)
    (MG.localization (identities C) h))

theorem accepts_test (a : K ⟶ Mapping (localized C) H) :
    accept (a ≫ test C H) = tensorMap (localize C) (𝟙 K) ≫ represent _ _ K a := by
  rw [accept,Category.assoc,test_map,represent_pre]

theorem restricts (a : tensor (localized C) K ⟶ H) :
    Accepts (tensorMap (localize C) (𝟙 K) ≫ a) := by
  obtain ⟨b,rfl⟩ := (represent _ _ _).surjective a
  rw [← accepts_test]
  exact accepts _

theorem lifting (d : Complete H) (j : K ⟶ L) [Mono j]
    (a : tensor (localized C) K ⟶ H) (b : tensor (ordinary C) L ⟶ H)
    (e : tensorMap (localize C) (𝟙 K) ≫ a = tensorMap (𝟙 (ordinary C)) j ≫ b) (w : Accepts b) :
    ∃ c : tensor (localized C) L ⟶ H,
      tensorMap (𝟙 (localized C)) j ≫ c = a ∧ tensorMap (localize C) (𝟙 L) ≫ c = b := by
  obtain ⟨u,rfl⟩ := (represent _ _ _).surjective a
  obtain ⟨v,rfl⟩ := (range_accept b).mp w
  have l : HasLiftingProperty j (test C H) := test_rlp C d _ (by infer_instance)
  have sq : CommSq u j (test C H) v := ⟨accept_injective (by rw [accepts_test,parameter,e])⟩
  exact ⟨represent _ _ _ sq.lift,by rw [← represent_parameter,sq.fac_left],
    by rw [← accepts_test,sq.fac_right]⟩

end
end WeakUnits.Geometry.Localization
