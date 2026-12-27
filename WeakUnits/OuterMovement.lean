module
public import WeakUnits.MapTriple

@[expose] public section

/-! # Moving a cut through a flanking band by removing its inlet sheets -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

open Adjoin in
inductive Outer (R : Amount G) :
    Flank G → Flank (Adjoin G) → Flank (Adjoin G) → Flank (Adjoin G) → Prop where
  | nil : Outer R none none none none
  | add {a : Tile G} {d e : Tile (Adjoin G)} : Plain R a → Vt (later R a) d e →
    Outer R (some a) (some d) (some (inlet R a)) (some e)

namespace Outer
open Adjoin
variable {p q s d₁ d₂ e₁ e₂ g₁ g₂ h₁ h₂ v₁ v₂ : Flank (Adjoin G)}

theorem unique (u : Outer R l p q s) (v : Outer R l p d₁ d₂) : q = d₁ ∧ s = d₂ := by
  cases u with
  | nil => cases v; exact ⟨rfl,rfl⟩
  | add _ h => cases v with | add _ k => exact ⟨rfl,congrArg some (h.unique k)⟩

theorem make (r : Ready R l) (h : outputs l = inputs p) : ∃ q s, Outer R l p q s := by
  cases l <;> cases p <;> simp only [inputs,outputs,Option.map] at h
  · exact ⟨_,_,.nil⟩
  · contradiction
  · contradiction
  have t := r rfl
  obtain ⟨_,u⟩ := Product.down ((peeled R t).vertical.2.2.symm.trans (Option.some.inj h))
  exact ⟨_,_,.add t u⟩

theorem boundary (k : Outer R l p q s) : outputs l = inputs p ∧ inputs q = inputs l := by
  cases k with
  | nil => exact ⟨rfl,rfl⟩
  | add w h =>
    have u := (peeled R w).vertical
    exact ⟨congrArg some (u.2.2.trans h.vertical.2.1),congrArg some u.1.symm⟩

theorem square (k : Outer R l p q s) :
    ∃ u, Down (l.map (pad R).act) p u ∧ Down q s u := by
  cases k with
  | nil => exact ⟨_,.nil,.nil⟩
  | add w h =>
    have t := peeled R w
    obtain ⟨_,u⟩ := Product.down (t.vertical.2.2.trans h.vertical.2.1)
    exact ⟨_,.add u,.add (t.assoc u h)⟩

theorem plain_product {axis : Fin 4} (h : Product (free (paths E).next G) axis a b c)
    (u : Plain R a) (v : Plain R b) : Plain R c :=
  fun γ p => ((present_sum h).mp p).elim (u γ) (v γ)

theorem compose (u : Outer R l p q s) (v : Outer R r d₁ p d₂) :
    ∃ t k, Down l r t ∧ Down s d₂ k ∧ Outer R t d₁ q k := by
  cases u with
  | nil => cases v; exact ⟨_,_,.nil,.nil,.nil⟩
  | @add a x y h p =>
    cases v with
    | @add b z w j r =>
      have t := peeled R h
      have d := peeled R j
      obtain ⟨c,g⟩ := Product.down (x := a) (y := b) (t.vertical.2.2.trans
        (p.vertical.2.1.trans d.vertical.1.symm))
      have k := plain_product g h j
      have m := beyond R g k
      obtain ⟨v,q⟩ := Product.down (p.vertical.2.2.trans (d.vertical.2.1.trans r.vertical.1.symm))
      obtain ⟨j',s⟩ := Product.down (d.vertical.2.2.trans r.vertical.2.1)
      have n := p.assoc q (d.assoc s r)
      have e := m.2.unassoc s n
      refine ⟨_,_,.add g,.add q,?_⟩
      have l : Outer R (some c) (some z) (some (inlet R c)) (some v) := .add k e
      rw [m.1] at l
      exact l

end Outer

end Ribbon

end
end WeakUnits.Cells.Plane
