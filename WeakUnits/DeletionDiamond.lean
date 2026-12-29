module
public import WeakUnits.RelationsOrder

@[expose] public section

/-! # The diamond for deleting distinct maximal globes in either order -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {i : (theta n).hom g x} {j : (theta n).hom w x}
    {p : (theta n).hom x y} {q : (theta n).hom x z}

theorem two_losses {t : (theta n).Obj} {d : (theta n).hom y t}
    (u : Removes i p) (v : Removes ((theta n).mul j p) d)
    (hw : (Support.thetaSystem n).globe w) (hj : (Support.thetaSystem n).inert j)
    (m : Maximal j) {r : (theta n).Obj} (a : (theta n).hom r x)
    (hr : (Support.thetaSystem n).globe r) (ha : (Support.thetaSystem n).inert a) :
    Lowered (yo t) ((theta n).mul a ((theta n).mul p d)) ↔
      (r = g ∧ HEq a i) ∨ (r = w ∧ HEq a j) := by
  constructor
  · intro l
    by_cases k : r = g ∧ HEq a i
    · exact .inl k
    have b := remains u a hr ha k
    rw [← (theta n).assoc] at l
    obtain ⟨rfl,e⟩ := v.only _ hr b l
    have eq := eq_of_heq e
    exact .inr ⟨rfl,heq_of_eq (unique_live u.split hw hj m ha (eq ▸ b) eq.symm).symm⟩
  rintro (⟨rfl,e⟩|⟨rfl,e⟩)
  · cases eq_of_heq e
    exact imposed p (X := yo t) d a hr ha u.lost
  cases eq_of_heq e
  rw [← (theta n).assoc]
  exact v.lost

theorem diamond (u : Removes i p) (v : Removes j q)
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (hw : (Support.thetaSystem n).globe w) (hj : (Support.thetaSystem n).inert j)
    (ne : ¬ (g = w ∧ HEq i j)) :
    ∃ (t : (theta n).Obj) (r : (theta n).hom y t) (s : (theta n).hom z t),
      Removes ((theta n).mul j p) r ∧ Removes ((theta n).mul i q) s ∧
        (theta n).mul p r = (theta n).mul q s := by
  have mi : Maximal i := is_terminal_generator u hg hi
  have mj : Maximal j := is_terminal_generator v hw hj
  have a := remains u j hw hj (fun e => ne ⟨e.1.symm,e.2.symm⟩)
  have b := remains v i hg hi ne
  obtain ⟨t,r,hr⟩ := delete _ hw a (still_maximal u.split hw hj mj a)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) v.lost)
  obtain ⟨t',s,hs⟩ := delete _ hg b (still_maximal v.split hg hi mi b)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) u.lost)
  obtain ⟨rfl,e⟩ := quotient_eq (Collapse.compose u.split hr.split)
    (Collapse.compose v.split hs.split)
    (fun f a b h => (two_losses v hs hg hi mi f a b).mpr ((two_losses u hr hw hj mj f a b).mp h).symm)
    (fun f a b h => (two_losses u hr hw hj mj f a b).mpr ((two_losses v hs hg hi mi f a b).mp h).symm)
  exact ⟨t,r,s,hr,hs,eq_of_heq e⟩

end Quotients
end
end WeakUnits.Theta.Dimension
