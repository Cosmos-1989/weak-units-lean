module
public import WeakUnits.SubstitutedPaths

@[expose] public section

/-! # Injective fibrancy on the positive site with a formal terminal object -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

variable {P : Space W} {X : Pre (cat W)}

theorem forget_fibrant (k : InjectiveFibrant X) : Fibrant (forget X) := by
  intro A B a m t b
  have s : ∀ y n, Function.Injective (((map a).val y).app (m := n)) := by
    rintro (_|y) n
    · exact fun _ _ h => h
    exact m y n
  have e : ∀ y, VerticalTest ((map a).val y) := by
    rintro (_|y)
    · have h : HEquiv ((map a).val none) := ⟨Pasting.identity _,.refl _,.refl _⟩
      exact fun {_ _ _} k => h.vertical (s none) k
    exact t y
  obtain ⟨r,u⟩ := k (map a) s e (out b)
  exact ⟨forgetMap r,Mor.ext fun y n v =>
    congrArg (fun f : Transform (presheaf A) X => (f.val (some y)).app (m := n) v) u⟩

def into {B : Pre (cat W)} (u : ∀ {n}, (B.obj none).obj n → False)
    (f : Mor (forget B) P) : Transform B (presheaf P) where
  val := fun
    | some x => f.val x
    | none => ⟨fun t => (u t).elim,fun _ t => (u t).elim⟩
  natural := by
    intro x y n g t
    cases y with
    | none => exact (u t).elim
    | some y =>
      cases x with
      | none => cases g
      | some x => exact f.natural g.val g.property t

theorem extend_fibrant (k : Fibrant P) : InjectiveFibrant (presheaf P) := by
  intro A B a m t b
  have u {n} (s : (B.obj none).obj n) : False := by
    obtain ⟨_,⟨z,_⟩,_⟩ := Pasting.ComponentsOf.vertical_onto
      (S := (a.val none).range) (t none) s
    exact Empty.elim ((b.val none).app z)
  obtain ⟨r,v⟩ := k (forgetMap a) (fun x => m (some x)) (fun x => t (some x)) (forgetMap b)
  refine ⟨into u r,Transform.ext ?_⟩
  rintro (_|x) n z
  · exact (u ((a.val none).app z)).elim
  exact congrArg (fun f : Mor (forget A) P => (f.val x).app (m := n) z) v


end Augmented
end
end WeakUnits.Theta.Positive
