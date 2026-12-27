module
public import WeakUnits.PrecedenceSubwords

@[expose] public section

/-! # A displacement height counting strict predecessors of the distinguished branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

namespace Shield
open Band

open Classical in
def red (D : Widths U) (x : Tile G) (α : Sigma G) : Weight G :=
  ⟨fun g => if Earlier D x ⟨_,g⟩ α then 1 else 0⟩

def height (D : Widths U) (x : Tile G) (α : Sigma G) (y : Tile G) :=
  area x + 1 - (red D x α).count y

theorem red_le (D : Widths U) (x : Tile G) (α : Sigma G) (y : Tile G) :
    (red D x α).count y ≤ area y := by
  let W := red D x α
  rw [← Weight.total]
  refine Tile.induction (F := fun t => W.count t ≤ (Weight.all G).count t) ?_ ?_ ?_ y
  · intro w g
    rw [Weight.single,Weight.single]
    unfold W red Weight.all
    dsimp
    split <;> decide
  all_goals
    intro a b c p h k
    rw [W.add p,(Weight.all G).add p]
    exact Nat.add_le_add h k

theorem red_zero (u : ∀ γ, Present y γ → ¬ Earlier D x γ α) :
    (red D x α).count y = 0 := by
  revert u
  let W := red D x α
  refine Tile.induction (F := fun y => (∀ γ, Present y γ → ¬ Earlier D x γ α) →
    W.count y = 0) ?_ ?_ ?_ y
  · intro w g p
    exact ite_eq_right (p ⟨_,g⟩ (Present.singleton _))
  all_goals
    intro a b c p h k u
    rw [W.add p,h (fun γ t => u γ (t.up (.left p))),k (fun γ t => u γ (t.up (.right p)))]

theorem red_pos (u : Present y γ) (d : Earlier D x γ α) : 0 < (red D x α).count y := by
  revert u
  let W := red D x α
  refine Tile.induction (F := fun y => Present y γ → 0 < W.count y) ?_ ?_ ?_ y
  · intro w g h
    obtain rfl := h.of_singleton
    have e : W.count (Tile.symbol g) = 1 := ite_eq_left d
    rw [e]
    decide
  all_goals
    intro a b c p h k u
    rw [W.add p]
    rcases (present_sum p).mp u with u|u
    · exact Nat.add_pos_left (h u) _
    exact Nat.add_pos_right _ (k u)

theorem height_bounds (D : Widths U) (α : Sigma G) (p : Subword y x) :
    0 < height D x α y ∧ height D x α y < area x + 2 := by
  have := Nat.le_trans (red_le D x α y) p.area_le
  unfold height
  omega

theorem height_down (h : Vt a b c) (s : Simple x) (p : Subword c x) (l : Present a α) :
    height D x α c = height D x α a := by
  unfold height
  rw [(red D x α).add h,red_zero (fun _ => Earlier.later h p s l)]
  rfl

theorem height_left (h : H a b c) (s : Simple x) (p : Subword c x) (l : Present a α) :
    height D x α c = height D x α a := by
  unfold height
  rw [(red D x α).add h,red_zero (fun _ => Earlier.across_rev h p s l)]
  rfl

theorem height_right (h : H a b c) (s : Simple x) (p : Subword c x) (l : Present b α) :
    height D x α c = height D x α b := by
  unfold height
  rw [(red D x α).add h,red_zero (fun _ t => Earlier.across h p s t l),Nat.zero_add]

end Shield

end Paths

end
end WeakUnits.Cells.Plane
