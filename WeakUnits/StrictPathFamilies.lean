module
public import WeakUnits.NativeWalkFamilies
public import WeakUnits.NestedFamilies
public import WeakUnits.IndexedStrictMaps
public import WeakUnits.RelativeComparison

@[expose] public section

/-! # The three cases of relative comparison on actual strict maps -/

namespace WeakUnits.Theta.Indexed
open Site Positive Positive.PureSite
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open Cells.Plane Cells.Plane.Comparison View
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {T : Pre (theta 4)} {R : Pre (siteCat 4)} {A : Fin 2 → Four.{0}}
    (b : ∀ j, AtThree.FullLabels (A j) R)

/-- Compose the strict projection with the given pure labelling
at the target in the indicated degree, before doing any extension. -/
def strictEnds {n : Nat} (v : View n) {Z : Pre (siteCat n)} {P : Four.{0}}
    (l : ∀ j, NatMap (v.nerve (A j)) (Z.level 0))
    (a : ∀ j, StrictMap P (A j)) (j : Fin 2) :
    (space (full (v.nerve P)) Z).obj 0 :=
  ((v.map (a j)).seq (l j)).label

abbrev ends₁ (a : ∀ j, StrictMap (free₁ E) (A j)) :=
  strictEnds height₁ (Z := Presents.lower₁ R) (fun j => lab₁ (b j)) a

abbrev ends₂ (a : ∀ j, StrictMap (free₂ G) (A j)) :=
  strictEnds height₂ (Z := Presents.lower₂ R) (fun j => lab₂ (b j)) a

abbrev ends₃ (a : ∀ j, StrictMap (free₃ K) (A j)) :=
  strictEnds height₃ (Z := Presents.lower₃ R) (fun j => lab₃ (b j)) a

theorem ends₂_eq (a : ∀ j, StrictMap (free₂ G) (A j)) :
    ends₂ b a = fun j => (input (b j) (a j)).scene :=
  funext fun j => Site.Label.ext fun t _ => Levels.value (b j) (a j) t

variable (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
include u k z

theorem strict_one (a : ∀ j, StrictMap (free₁ E) (A j)) :
    (letters₁ E).Comparison (ends₁ b a) := by
  apply Alphabet.comparison _ _ (u.degree₁ k z).fibrant.injective
  intro D d i
  exact PathCode.native_family (u.degree₁ k z).fibrant d i _

theorem strict_two (a : ∀ j, StrictMap (free₂ G) (A j))
    (c : ∀ j, AtThree.Coverage (b j)) :
    (letters₂ G).Comparison (ends₂ b a) := by
  rw [ends₂_eq]
  apply Alphabet.comparison _ _ (u.degree₂ k z).fibrant.injective
  intro D d i
  exact StrictInput.relative u k z (fun j => input (b j) (a j)) c ⟨D,d,i⟩

theorem strict_three (a : ∀ j, StrictMap (free₃ K) (A j)) :
    (letters₃ K).Comparison (ends₃ b a) := by
  apply Alphabet.comparison _ _ (u.degree₃ k z).fibrant.injective
  intro D d i
  exact relative_comparison₃ u k z K d i _

end
end WeakUnits.Theta.Indexed
