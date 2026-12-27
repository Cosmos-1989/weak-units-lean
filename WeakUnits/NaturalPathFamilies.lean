module
public import WeakUnits.NaturalFactors
public import WeakUnits.NaturalComparison
public import WeakUnits.NativeWalkFamilies

@[expose] public section

/-! # Natural comparison in each dimension with a prescribed family -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
noncomputable section
variable {J : Category.{0,0}} {R : Target J (siteCat 4)}
    {B : Sides R} {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
    (H : Common R)
include H

theorem first_families {M : StrictAction (J := J) (fun a => free₁ (E a))}
    (P : Span B M) (h : Preserves₁ M) :
    Action.Comparison (fun a => letters₁ (E a)) h.action (Z := R.at₁) P.ends₁ := by
  have s (a) := ((H.presents a).degree₁ (H.complete a) (H.top a)).fibrant
  apply Action.comparison _ _ _ H.split.lower.lower.lower (fun a => (s a).injective)
  intro a b f
  apply Alphabet.comparison _ _ (s a).injective
  intro D d i
  exact PathCode.native_family (s a) d i _

theorem plane_families {M : StrictAction (J := J) (fun a => free₂ (G a))}
    (P : Span B M) (h : Preserves₂ M) (c : ∀ j, (B.labelled j).Covers) :
    Action.Comparison (fun a => letters₂ (G a)) h.action (Z := R.at₂) P.ends₂ := by
  have s (a) : InjectiveFibrant (R.at₂.obj a) :=
    ((H.presents a).degree₂ (H.complete a) (H.top a)).fibrant.injective
  apply Action.comparison _ _ _ H.split.lower.lower s
  intro a b f
  change (letters₂ (G b)).Comparison
    (fun j => (allLabels _ _).app ((cross (height₂.source M) R.at₂ f).app (P.ends₂ j)))
  erw [funext (P.across_value f)]
  apply Alphabet.comparison _ _ (s a)
  intro D d i
  exact StrictInput.relative (H.presents a) (H.complete a) (H.top a) (P.across f)
    (fun j => c j a) ⟨D,d,i⟩

theorem volume_families {M : StrictAction (J := J) (fun a => free₃ (K a))}
    (P : Span B M) (h : Preserves₃ M) :
    Action.Comparison (fun a => letters₃ (K a)) h.action (Z := R.at₃) P.ends₃ := by
  have s (a) := (H.presents a).degree₃ (H.complete a) (H.top a)
  apply Action.comparison _ _ _ H.split.lower (fun a => (s a).fibrant.injective)
  intro a b f
  apply Alphabet.comparison _ _ (s a).fibrant.injective
  intro D d i
  exact (letters₃ (K b)).relative d i _ (s a)

end
end WeakUnits.Theta.Indexed
