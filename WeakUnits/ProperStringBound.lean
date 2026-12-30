module
public import WeakUnits.LargeStringContraction
public import WeakUnits.AllArmsPadding

@[expose] public section

/-! # A strict two-coordinate bound on every proper subword -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Paths Paths.Arms
/-- The minimum counts every unary occurrence before the first branch
or after the last one, over all comparable extremal pairs. -/
def Minimum (D : Widths U) (x : Tile G) (k : Nat) :=
  (number D x = 0 ∧ k = 0) ∨
    ∃ a b, Ends D x a b ∧ k = total D x a b ∧
      ∀ c d, Ends D x c d → k ≤ total D x c d

theorem minimum_iff (D : Widths U) (s : Simple x) :
    Minimum D x n ↔ n = least D x := by
  constructor
  · rintro (⟨b,rfl⟩|⟨a,b,h,rfl,v⟩)
    · exact (no_branches b).symm
    have h' := counted (branches D G) h.first
      (Nat.lt_of_lt_of_eq Nat.zero_lt_one h.left.symm)
    obtain ⟨c,d,t,f⟩ := optimum s h'
    exact Nat.le_antisymm (Nat.le_trans (v c d t) (Nat.le_of_eq f.symm)) (least_le h)
  rintro rfl
  rcases Nat.eq_zero_or_pos (number D x) with b|b
  · exact Or.inl ⟨b,no_branches b⟩
  obtain ⟨a,c,h,f⟩ := optimum s b
  exact Or.inr ⟨a,c,h,f,fun _ _ => least_le⟩

def Smaller (D : Widths U) (x : Tile G) (q : Tile K) :=
  number D q < number D x ∨
    (number D q = number D x ∧ ∃ m n, Minimum D q m ∧ Minimum D x n ∧ m < n)

theorem proper_bound (D : Widths U) (a : Simple x) (b : Simple r) (s : Seamless r)
    (h : 0 < number D x) (j : number D r = number D x) (k : least D r = least D x)
    {q : Tile K} (t : Subword q r) (v : q ≠ r) : Smaller D x q := by
  have z : number D q ≤ number D r := t.nonincrease _
  rcases Nat.eq_or_lt_of_le z with u|u
  · exact .inr ⟨u.trans j,_,_,(minimum_iff D (b.subword t)).mpr rfl,
      (minimum_iff D a).mpr rfl,Nat.lt_of_lt_of_eq
        (strictly_less t b u s (j.symm ▸ h) v) k⟩
  exact .inl (Nat.lt_of_lt_of_eq u j)

end
end WeakUnits.Cells.Plane.Tiling
