module
public import WeakUnits.AdjacentBoxes

@[expose] public section

/-! # Both ends of an internal wire agree on its protected status -/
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

structure Pair (D : Widths U) (x : Tile G) (α β : Sigma G) : Prop where
  simple : Simple x
  left : branch D α
  right : branch D β
  order : Earlier D x α β
  unary_arm : ∀ ⦃a⦄, Arm D x α β a → unary D (Tile.symbol a.2)


theorem pair (s : Simple x) (h : Longest D x l) (e : Extremes D l) :
    Pair D x e.initial e.final :=
  ⟨s,e.left,e.right,e.ordered h.path,fun _ => e.arm_unary s h⟩

theorem no_arm (a : Pair D x α β) (b : branch D γ) : ¬ Arm D x α β γ := by
  intro p
  have t := (no_branch D _).mpr (a.unary_arm p)
  exact Nat.zero_ne_one (t.symm.trans b)

namespace Pair
variable (d : Pair D x α β)
include d

theorem distinct : α ≠ β := by
  intro h
  subst β
  exact Earlier.irrefl d.simple _ d.order

theorem agreement (t : Adjacent D x γ δ) :
    (Arm D x α β γ ∨ γ = β) ↔ (Arm D x α β δ ∨ δ = α) := by
  constructor
  · rintro (p|rfl)
    · rcases p with p|p
      · rcases t.next d.simple (d.unary_arm (.inl p)) p with r|r
        · exact .inr r
        exact .inl (.inl r)
      exact .inl (.inr (Earlier.trans d.simple p t.earlier))
    exact .inl (.inr t.earlier)
  rintro (p|rfl)
  · rcases p with p|p
    · exact .inl (.inl (Earlier.trans d.simple t.earlier p))
    rcases t.prev d.simple (d.unary_arm (.inr p)) p with r|r
    · exact .inr r
    exact .inl (.inr r)
  exact .inl (.inl t.earlier)

theorem internal (M : Nat) (t : Adjacent D x γ δ) :
    (output D x α β M γ = 0 ∧ input D x α β M δ = 0 ∧ (Arm D x α β γ ∨ γ = β)) ∨
    (output D x α β M γ = M ∧ input D x α β M δ = M ∧ ¬ (Arm D x α β γ ∨ γ = β)) := by
  unfold output input
  by_cases p : Arm D x α β γ ∨ γ = β
  · exact .inl ⟨ite_eq_left p,ite_eq_left ((d.agreement t).mp p),p⟩
  right
  rw [ite_eq_right p,ite_eq_right (mt (d.agreement t).mpr p),
    ite_eq_right (Earlier.not_input d.simple t.earlier),
    ite_eq_right (Earlier.not_output d.simple t.earlier)]
  exact ⟨rfl,rfl,p⟩

omit d

theorem exterior_input (M : Nat) (t : ExteriorIn D x γ) :
    input D x α β M γ = 0 ∨ input D x α β M γ = 2*M := by
  rw [input,ite_eq_left t]
  split <;> simp

theorem exterior_output (M : Nat) (t : ExteriorOut D x γ) :
    output D x α β M γ = 0 ∨ output D x α β M γ = 2*M := by
  rw [output,ite_eq_left t]
  split <;> simp

end Pair

end Shield

end Paths

end
end WeakUnits.Cells.Plane
