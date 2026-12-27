module
public import WeakUnits.RelativeSpineLift

@[expose] public section

/-! # Every map lifting inner horns lifts the spine inclusions -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
open CSS (row rowMap spine)
open Rows (skip)
variable {m n k : Nat} {X : Space.{u} 1} {Y : Space.{v} 1}
    {p : Hom X Y} {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}

theorem thicken_lift (h : InnerLifts p) (i : Fin (n+1)) (J : Fin (n+1) → Prop)
    (e : ¬ J i) : Lift (thick i J) p := by
  induction n with
  | zero => exact lift_all fun _ => .inl (.inl fun _ => by omega)
  | succ n ih =>
    suffices ∀ k, (∀ j, k ≤ j.val → j ≠ i → J j) → Lift (thick i J) p from
      this (n+2) (fun j s => by omega)
    intro k
    induction k generalizing J with
    | zero =>
      intro t
      exact all_other h _ (fun j => t j (Nat.zero_le _)) e
    | succ k lower =>
      intro t
      by_cases u : ∃ j, j.val = k ∧ j ≠ i ∧ ¬ J j
      · obtain ⟨j,rfl,ne,m⟩ := u
        let L := fun a => J a ∨ a = j
        have v : ¬ L i := fun a => a.elim e (Ne.symm ne)
        have s := lower L v (by
          intro b l nb
          by_cases g : b = j
          · exact .inr g
          exact .inl (t b (by omega) nb))
        obtain ⟨l,rfl⟩ := preimage (Ne.symm ne)
        have a := (add_face (j := j) (J := L) (Or.inr rfl) l).descend s (ih l _ v)
        rw [show without L j = J from expand_face _ _ m] at a
        exact a
      apply lower J e
      intro j g ne
      by_cases z : j.val = k
      · exact Classical.byContradiction (fun r => u ⟨j,z,ne,r⟩)
      exact t j (by omega) ne

theorem cut_lift (h : InnerLifts p) (i : Fin (n+1)) : Lift (cut i) p := by
  have t : thick i (fun _ => False) = cut i := by
    apply part_ext
    intro q k d
    exact ⟨fun w => w.elim id (fun ⟨_,b,_⟩ => b.elim),Or.inl⟩
  rw [← t]
  exact thicken_lift h _ _ id

theorem spine_lift (h : InnerLifts p) (n : Nat) : Lift (spine n) p := by
  induction n with
  | zero => exact lift_all fun _ _ _ => by omega
  | succ n ih =>
    cases n with
    | zero => exact lift_all fun _ _ _ => by omega
    | succ n =>
      let i : Fin (n+3) := ⟨n+1,by omega⟩
      have tail : Lift (spine (n+2 - i.val)) p := by
        rw [show n+2-i.val = 1 from by dsimp [i]; omega]
        exact lift_all fun _ _ _ => by omega
      exact (add_early i).descend ((add_late i).descend (cut_lift h i) tail) ih

end
end WeakUnits.Rezk.Kan.MG.Inner
