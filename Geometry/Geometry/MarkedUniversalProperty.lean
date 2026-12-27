module
public import Geometry.LocalizationTests
public import Geometry.DiagramComponents

@[expose] public section

/-! # Restriction to families taking weak arrows to components of identities -/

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

open SSet Limits

def identity (H : Diagram.{1}) (x : (column H 0) _⦋0⦌) : (column H 1) _⦋0⦌ :=
  (H.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) x

theorem identity_eq (x : (column H 0) _⦋0⦌) : MG.identity (read H) x = identity H x := by
  have w : Large.simplex (Tamsamani.Delta.drop 1) = SimplexCategory.σ 0 := by decide
  change (column H 1).map (𝟙 (op ⦋0⦌))
    ((H.map (Large.simplex (Tamsamani.Delta.drop 1)).op).app _ x) = _
  rw [w,CategoryTheory.Functor.map_id]
  rfl

def EquivalenceEdge (H : Diagram.{1}) (x : (column H 1) _⦋0⦌) :=
  ∃ y, π₀.mk (X := column H 1) x = π₀.mk (X := column H 1) (identity H y)

theorem weak_iff (x : (column H 1) _⦋0⦌) : MG.Weak (read H) x ↔ EquivalenceEdge H x := by
  unfold MG.Weak EquivalenceEdge
  apply exists_congr
  intro y
  erw [← identity_eq (H := H) y]
  exact (components H 1).injective.eq_iff.symm

def Inverts (b : tensor (ordinary C) K ⟶ H) :=
  ∀ x : ComposableArrows (Base C) 1,
    weak C (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) →
    ∀ t : K _⦋0⦌, EquivalenceEdge H ((b.app (op ⦋1⦌)).app (op ⦋0⦌) (x,t))

omit [(weak C).IsMultiplicative] in
theorem inverts_iff (b : tensor (ordinary C) K ⟶ H) : Inverts b ↔ Accepts b :=
  ⟨fun h x e t => (weak_iff _).mpr (h x e t),fun h x e t => (weak_iff _).mp (h x e t)⟩

/-- The relative lifting property is strict on the prescribed parameter subobject. -/
theorem universal (d : Complete H) (j : K ⟶ L) [Mono j]
    (a : tensor (localized C) K ⟶ H) (b : tensor (ordinary C) L ⟶ H)
    (e : tensorMap (localize C) (𝟙 K) ≫ a = tensorMap (𝟙 (ordinary C)) j ≫ b) :
    Inverts b ↔ ∃ c : tensor (localized C) L ⟶ H,
      tensorMap (𝟙 (localized C)) j ≫ c = a ∧ tensorMap (localize C) (𝟙 L) ≫ c = b := by
  rw [inverts_iff]
  refine ⟨lifting d j a b e,?_⟩
  rintro ⟨c,_,rfl⟩
  exact restricts c

theorem absolute (d : Complete H) (b : tensor (ordinary C) K ⟶ H) :
    Inverts b ↔ ∃ c : tensor (localized C) K ⟶ H, tensorMap (localize C) (𝟙 K) ≫ c = b := by
  rw [inverts_iff]
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := (range_accept b).mp h
    have m : HasLiftingProperty (initial.to K) (test C H) := test_rlp C d _ (by infer_instance)
    have sq : CommSq (initial.to _) (initial.to K) (test C H) v := ⟨by subsingleton⟩
    exact ⟨represent _ _ _ sq.lift,by rw [← accepts_test,sq.fac_right]⟩
  rintro ⟨c,rfl⟩
  exact restricts c

end
end WeakUnits.Geometry.Localization
