module
public import WeakUnits.FreshSheets

@[expose] public section

/-! # Distinct occurrences remain distinct after inserting the fresh unary boxes -/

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

theorem back_count (x : Tile (Adjoin G))
    (k : countedOn (added α d h i e) x α β d false)
    (t : Back (ink β true) x n u) :
    (mark (added α d h i e)).count u ≤ (mark α).onGen β.2 := by
  have l : (mark (added α d h i e)).count u ≤ 1 ∧
      (Present u (added α d h i e) → α = β) := by
    cases t with
    | zero => exact ⟨k.1,fun p => (k.2 p).1⟩
    | @add _ b _ a g =>
      have v := in_sheet (α := α) (d := d) (h := h) (i := i) (e := e) a
      constructor
      · rw [Weight.add _ g]
        have p : ¬ (Present x (added α d h i e) ∧ Present b (added α d h i e)) := by
          rintro ⟨l,r⟩
          exact Bool.false_ne_true ((k.2 l).2.symm.trans (v.2 r).2)
        unfold Present at p
        have := k.1
        have := v.1
        omega
      intro f
      exact ((present_sum g).mp f).elim (fun b => (k.2 b).1) (fun b => (v.2 b).1)
  rw [mark_single]
  split
  · exact l.1
  next g =>
    exact Nat.le_of_not_gt (fun a => g (l.2 a).symm)

theorem at_box (R : Amount G) (β : Sigma G) :
    (mark (added α d h i e)).count ((pad R).act (Tile.symbol β.2)) ≤ (mark α).onGen β.2 := by
  obtain ⟨x,f,g⟩ := made R β.2
  exact back_count x (in_front f) g

theorem fresh_count (R : Amount G) (x : Tile G) :
    (mark (added α d h i e)).count ((pad R).act x) ≤ (mark α).count x := by
  let W := mark (added α d h i e)
  refine Tile.induction (F := fun x => W.count ((pad R).act x) ≤ (mark α).count x)
    (fun g => at_box R ⟨_,g⟩) ?_ ?_ x
  all_goals
    intro x y z p u v
    rw [W.add ((pad R).products p),Weight.add _ p]
    exact Nat.add_le_add u v

theorem simple_pad (R : Amount G) (s : Simple x) : Simple ((pad R).act x) := by
  rintro ⟨w,g⟩
  cases g with
  | @old w g =>
    exact Nat.le_trans (Nat.le_of_eq (multiplicity R ⟨w,g⟩ x)) (s _)
  | extra a d h i e =>
    exact Nat.le_trans (fresh_count R x) (s a)

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
