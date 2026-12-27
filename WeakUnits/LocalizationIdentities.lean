module
public import WeakUnits.LocalizationFactorization
public import WeakUnits.CompletedComparisons

@[expose] public section

/-! # Identity markings in the four relative categories -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B} {F : RelFun C D}
open Rewriting.Construction.Tower.Replacement
open Theta.Positive.Rect.Multi (four realizeFour truncated)
open Tamsamani.Coordinates.Completion (toTam realize toTheta)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Recursive.Essential (sets)

theorem theta_ids : Ids models :=
  fun _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem source_ids : Ids withHoms := by
  intro X
  apply (realizes_iff _).mp
  rw [realizationFunctor.one]
  exact theta_ids _

theorem folded_ids (n) : Ids (truncated n).target :=
  fun _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem globular_ids (n) : Ids (truncated n).source :=
  fun _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem tam_ids (n) : Ids (sets.{0} n) := by
  intro x
  apply Tamsamani.Recursive.Essential.of_iso (f := Hom.id x.val)
  exact fun _ _ => ⟨fun _ _ e => e,fun x => ⟨x,rfl⟩⟩

end MG

end
end WeakUnits.Rezk.Kan
