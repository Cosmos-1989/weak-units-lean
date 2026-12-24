module
public import WeakUnits.ConcreteDescent

@[expose] public section

/-! # A single mark at every named occurrence -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

open scoped Classical

def mark (a : Sigma G) : Weight G :=
  ⟨fun g => if (⟨_,g⟩ : Sigma G) = a then 1 else 0⟩

def Simple (x : Tile G) := ∀ a, (mark a).count x ≤ 1
def Present (x : Tile G) (a : Sigma G) := 0 < (mark a).count x

theorem mark_self (α : Sigma G) : (mark α).onGen α.2 = 1 := ite_eq_left rfl

theorem mark_single (α β : Sigma G) :
    (mark α).onGen β.2 = if β = α then 1 else 0 := rfl

theorem tally_cons (W : Weight G) (α : Sigma G) (l : List (Sigma G)) :
    tally W (α :: l) = W.onGen α.2 + tally W l := append W [α] l

theorem tally_positive {α : Sigma G} (e : α ∈ l) : 0 < tally (mark α) l := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem e
  rw [append,tally_cons,mark_self]
  omega

theorem present (p : travel D x i j l) (h : α ∈ l) : Present x α :=
  Nat.lt_of_lt_of_le (tally_positive h) (limit _ _ p)

theorem Simple.subword (p : Simple y) (e : Subword x y) : Simple x :=
  fun a => Nat.le_trans (e.nonincrease _) (p a)

theorem Simple.disjoint {i} (p : Simple z) (e : Product (free U.next G) i x y z)
    (a : Present x α) (b : Present y α) : False := by
  have h := p α
  rw [(mark α).add e] at h
  unfold Present at *
  omega

open Wiring.Address

theorem mark_le {x : Tile (Tagged G)} (a : Sigma (Tagged G)) :
    (mark a).count x ≤ (Wiring.Address.times G (Wiring.Address.first a.2.2)).count x := by
  let T := Wiring.Address.times G (Wiring.Address.first a.2.2)
  refine Tile.induction (F := fun x => (mark a).count x ≤ T.count x) ?_ ?_ ?_ x
  · intro w g
    change (mark a).onGen g ≤ T.onGen g
    rw [mark_single a ⟨w,g⟩]
    split
    · next e =>
      subst a
      exact Nat.le_of_eq (ite_eq_left rfl).symm
    exact Nat.zero_le _
  all_goals
    intro x y z p l r
    rw [(mark a).add p,T.add p]
    exact Nat.add_le_add l r

theorem simple_named {x : Tile (Tagged G)} (p : Distinct x) : Simple x :=
  fun a => Nat.le_trans (mark_le a) (p _)

end Paths

end
end WeakUnits.Cells.Plane
