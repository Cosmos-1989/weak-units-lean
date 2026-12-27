module
public import WeakUnits.ArmEndpoints

@[expose] public section

/-! # The all-arms cost of the paper on separately named occurrences -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

open scoped Classical

/-- Count every occurrence on any incoming arm of the first branch
or any outgoing arm of the last branch. -/
def weight (D : Widths U) (x : Tile G) (α β : Sigma G) : Weight G where
  onGen a := if Shield.Arm D x α β ⟨_,a⟩ then 1 else 0

abbrev total (D : Widths U) (x : Tile G) (α β : Sigma G) := (weight D x α β).count x

theorem arm_pos (h : Present y γ) (k : Shield.Arm D x α β γ) :
    0 < (weight D x α β).count y :=
  counted _ h (Nat.lt_of_lt_of_eq Nat.zero_lt_one (ite_eq_left k).symm)

theorem cut_weight (p : Subword x y) (s : Simple y) (a : Present x α) (b : Present x β) :
    total D x α β = (weight D y α β).count x := by
  apply congruent
  intro c h
  have t : Shield.Arm D x α β c ↔ Shield.Arm D y α β c :=
    ⟨fun e => e.imp (Earlier.lift p) (Earlier.lift p),
     fun e => e.imp (Earlier.restrict p s h a) (Earlier.restrict p s b h)⟩
  simp only [weight,t]

theorem exists_optimal (D : Widths U) (s : Simple x) (t : 0 < number D x) :
    ∃ a : Sigma G × Sigma G, Ends D x a.1 a.2 ∧
      ∀ b : Sigma G × Sigma G, Ends D x b.1 b.2 → total D x a.1 a.2 ≤ total D x b.1 b.2 := by
  obtain ⟨α,β,h⟩ := exists_ends s t
  exact minimize (fun a : Sigma G × Sigma G => Ends D x a.1 a.2)
    (fun a => total D x a.1 a.2) ⟨(α,β),h⟩

def least (D : Widths U) (x : Tile G) : Nat :=
  if h : Simple x ∧ 0 < number D x then
    let a := (exists_optimal D h.1 h.2).choose
    total D x a.1 a.2
  else 0

theorem no_branches (e : number D x = 0) : least D x = 0 :=
  dite_eq_right fun h => Nat.ne_of_gt h.2 e

theorem optimum (s : Simple x) (t : 0 < number D x) :
    ∃ α β, Ends D x α β ∧ least D x = total D x α β := by
  have p := exists_optimal D s t
  exact ⟨p.choose.1,p.choose.2,p.choose_spec.1,dite_eq_left ⟨s,t⟩⟩

theorem least_le (h : Ends D x α β) : least D x ≤ total D x α β := by
  have t := counted (branches D G) h.first (Nat.lt_of_lt_of_eq Nat.zero_lt_one h.left.symm)
  unfold least
  rw [dite_eq_left (And.intro h.simple t)]
  exact (exists_optimal D h.simple t).choose_spec.2 (α,β) h

theorem monotone (p : Subword x y) (s : Simple y) (e : number D x = number D y) :
    least D x ≤ least D y := by
  rcases Nat.eq_zero_or_pos (number D y) with b|b
  · rw [no_branches (e.trans b)]; exact Nat.zero_le _
  obtain ⟨α,β,h,r⟩ := optimum s b
  have u := h.restrict p e
  rw [r]
  refine Nat.le_trans (least_le u) ?_
  rw [cut_weight p s u.first u.last]
  exact p.nonincrease _

end
end WeakUnits.Cells.Plane.Paths.Arms
