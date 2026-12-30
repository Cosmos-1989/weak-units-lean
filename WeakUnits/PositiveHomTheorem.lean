module
public import WeakUnits.PositiveLocalizedHoms

@[expose] public section

/-! # A natural bijection with components for the actual word localization -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
/-- Injectivity against the objectwise weak monomorphisms. -/
def Injective (R : Space W) : Prop :=
  ∀ {A B : Space W} (u : Mor A B), (∀ t n, Function.Injective (@(u.val t).app n)) →
    (∀ t, KanTest (u.val t)) → ∀ f : Mor A R, ∃ g : Mor B R, u.seq g = f

theorem fibrant (v : Injective R) : Fibrant R :=
  fun f i w => v f i (fun x => KanTest.of_extension (i x) (w x))

/-- The ordinary localization is computed by actual positive maps.
A single bivariant family computes all hom sets with injective target. -/
theorem localized_maps (W : Wide C) :
    ∃ D : ∀ (P R : Space W), Injective R → (P.maps R).components → (all W).loc.Hom P R,
      (∀ P R h, Function.Injective (D P R h) ∧ Function.Surjective (D P R h)) ∧
      (∀ {P R} h (f : Mor P R), D P R h ((P.maps R).cls f.plain) = (all W).embed.map f) ∧
      (∀ {P Q R} h (f : Mor P Q) (z : (Q.maps R).components),
        D P R h ((f.into R).components z) = (all W).loc.mul ((all W).embed.map f) (D Q R h z)) ∧
      (∀ {P Q R} h k (g : Mor Q R) (z : (P.maps Q).components),
        D P R h ((g.out P).components z) = (all W).loc.mul (D P Q k z) ((all W).embed.map g)) ∧
      ∀ (P R : Space W), Injective R →
        (Nonempty (Ordinary.Iso (all W).loc P R) ↔ ∃ f : Mor P R, ∀ t, KanTest (f.val t)) := by
  exact ⟨fun P _ h => send P (fibrant h),
    fun P _ h => ⟨injective P (fibrant h),surjective P (fibrant h)⟩,
    fun h f => send_map (fibrant h) f,
    fun h f z => natural_pre (fibrant h) f z,
    fun h k g z => natural_post (fibrant h) (fibrant k) g z,
    fun _ _ h => equivalent (fibrant h)⟩

end
end WeakUnits.Theta.Positive.Derived
