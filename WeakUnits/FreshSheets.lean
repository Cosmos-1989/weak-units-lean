module
public import WeakUnits.ExtraOccurrences

@[expose] public section

/-! # Multiplicity and side of any added letter in a unary rectangle -/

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

theorem sheet_bound (p : Sheet (ink β f) k q j n u) :
    (mark (added α d h i e)).count u ≤ 1 ∧
      (Present u (added α d h i e) → α = β ∧ d = f ∧ j ≤ h ∧ h < j+n) := by
  induction p with
  | one t =>
    refine ⟨(row_bound t).1,fun a => ?_⟩
    obtain ⟨b,c,rfl,_⟩ := (row_bound t).2 a
    exact ⟨b,c,Nat.le_refl _,Nat.lt_succ_self _⟩
  | @snoc n x y z _ t k ih =>
    have v := row_bound (α := α) (d := d) (h := h) (i := i) (e := e) t
    constructor
    · rw [Weight.add _ k]
      have a : ¬ (Present x (added α d h i e) ∧ Present y (added α d h i e)) := by
        rintro ⟨l,r⟩
        exact Nat.ne_of_lt (ih.2 l).2.2.2 (v.2 r).2.2.1
      unfold Present at a
      omega
    intro a
    rcases (present_sum k).mp a with b|b
    · obtain ⟨g,l,r,u⟩ := ih.2 b
      exact ⟨g,l,r,by omega⟩
    obtain ⟨g,l,r,_⟩ := v.2 b
    exact ⟨g,l,by omega,by omega⟩

def countedOn (a : Sigma (Adjoin G)) (x : Tile (Adjoin G))
    (α β : Sigma G) (d f : Bool) :=
  (mark a).count x ≤ 1 ∧ (Present x a → α = β ∧ d = f)

theorem in_sheet (p : Sheet (ink β f) k q j n u) :
    countedOn (added α d h i e) u α β d f :=
  ⟨(sheet_bound p).1,fun q => ⟨((sheet_bound p).2 q).1,((sheet_bound p).2 q).2.1⟩⟩

theorem old_empty (β : Sigma G) :
    (mark (added α d h i e)).count (Tile.symbol (old β.2)) = 0 := by
  rw [Weight.single,mark_single _ ⟨_,old β.2⟩]
  apply ite_eq_right
  intro k
  have g : (Option.none : Option (Sigma G × Bool × Nat × Nat)) = some (α,d,h,i) :=
    congrArg index k
  contradiction

theorem in_front (t : Front (ink β false) (Tile.symbol (old β.2)) n u) :
    countedOn (added α d h i e) u α β d false := by
  cases t with
  | zero => simp [countedOn,Present,old_empty]
  | add p t =>
    unfold countedOn Present
    rw [Weight.add _ t,old_empty,Nat.add_zero]
    exact in_sheet p

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
