module
public import WeakUnits.OptimalPivot
public import WeakUnits.SurvivingLetters

@[expose] public section

/-! # Each inserted letter occurs in just one row, port, side and layer -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

abbrev added (α : Sigma G) (d : Bool) (h i : Nat) (e : Sigma E) : Sigma (Adjoin G) :=
  ⟨_,extra α d h i e⟩

def index : Sigma (Adjoin G) → Option (Sigma G × Bool × Nat × Nat)
  | ⟨_,.old _⟩ => .none
  | ⟨_,.extra b d h i _⟩ => some (b,d,h,i)

theorem same_tag {t : Sigma E} (p : added α d h i e = added β f m j t) :
    α = β ∧ d = f ∧ h = m ∧ i = j := by
  have q : some (α,d,h,i) = some (β,f,m,j) := congrArg index p
  simpa using q

theorem mark_limit (a : Sigma (Adjoin G)) {w} (g : Adjoin G w) :
    (mark a).count (Tile.symbol g) ≤ 1 := by
  rw [Weight.single,mark_single a ⟨w,g⟩]
  split <;> decide

theorem row_bound (p : Row (ink β f m) j q u) :
    (mark (added α d h i e)).count u ≤ 1 ∧
      (Present u (added α d h i e) → α = β ∧ d = f ∧ h = m ∧ j ≤ i) := by
  induction p with
  | single j t =>
    refine ⟨mark_limit _ _,fun a => ?_⟩
    obtain ⟨r,s,v,k⟩ := same_tag (t := t) (β := β) (f := f) (m := m) (j := j) a.of_singleton
    exact ⟨r,s,v,Nat.le_of_eq k.symm⟩
  | @cons j _ _ x y t _ _ k ih =>
    have s := mark_limit (added α d h i e) (ink β f m j t)
    rw [Weight.add _ k]
    constructor
    · rcases Nat.eq_zero_or_pos ((mark (added α d h i e)).count (Tile.symbol (ink β f m j t))) with r|r
      · rw [r,Nat.zero_add]; exact ih.1
      have g : Present (Tile.symbol (ink β f m j t)) (added α d h i e) := r
      have l := (same_tag (t := t) (β := β) (f := f) (m := m) (j := j) g.of_singleton).2.2.2
      have u : ¬ Present x (added α d h i e) := fun v => by
        have := (ih.2 v).2.2.2
        omega
      unfold Present at u
      omega
    intro a
    rcases (present_sum k).mp a with b|b
    · obtain ⟨r,s,v,l⟩ := same_tag (t := t) (β := β) (f := f) (m := m) (j := j) b.of_singleton
      exact ⟨r,s,v,Nat.le_of_eq l.symm⟩
    obtain ⟨r,s,v,l⟩ := ih.2 b
    exact ⟨r,s,v,Nat.le_of_succ_le l⟩

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
