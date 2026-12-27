module
public import WeakUnits.TripleRoutes

@[expose] public section

/-! # Both outer parts of a prefix aligned on the branch can supply inlet sheets -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

open Paths
variable {α β γ : Sigma G} {s q : Nat} {h : List (Sigma G)}

theorem OnLeft.sub (h : OnLeft l a b) : Subword a b := by
  cases h with
  | nil => exact .refl _
  | add q => exact .right q

theorem OnRight.sub (h : OnRight a l b) : Subword a b := by
  cases h with
  | nil => exact .refl _
  | add q => exact .left q

theorem Total.middle (p : A.Total x) : Subword A.mid x := by
  obtain ⟨b,l,r⟩ := p
  exact l.sub.trans r.sub

theorem Total.left_outside (p : A.Total x) (e : A.left = some y) (s : Simple x) :
    Subword y x ∧ ∀ γ, Present y γ → ¬ Present A.mid γ := by
  obtain ⟨b,l,r⟩ := p
  have u := r.sub
  rw [e] at l
  cases l with
  | add q => exact ⟨(Subword.left q).trans u,fun _ h k => (s.subword u).disjoint q h k⟩

theorem Total.right_outside (p : A.Total x) (e : A.right = some y) (s : Simple x) :
    Subword y x ∧ ∀ γ, Present y γ → ¬ Present A.mid γ := by
  obtain ⟨b,l,r⟩ := p
  have u := l.sub
  rw [e] at r
  cases r with
  | add q => exact ⟨.right q,fun _ h k => s.disjoint q (k.up u) h⟩

open Paths.Shield

def Ready (R : Amount G) (l : Flank G) := ∀ ⦃y⦄, l = some y → Plain R y

theorem Total.flanks {Q : Triple K} (p : A.Total a) (t : Aligned A Q)
    (s : Pair D x α β) (m : 0 < n) (e : Vt a b c) (u : Subword c x) (v : Present b α)
    (f : AtInputs D b α (width D (inputs Q.left)) (D.len Q.mid.src)) :
    Ready (policy D x α β n) A.left ∧ Ready (policy D x α β n) A.right := by
  have k := s.simple.subword u
  have d {y : Tile G} (q : Subword y a ∧ ∀ γ, Present y γ → ¬ Present A.mid γ) :
      Plain (policy D x α β n) y := by
    apply s.plain_before m u e v q.1
    exact fun γ h g => q.2 γ h (p.prior t e k (h.up q.1) v f g)
  exact ⟨fun _ w => d (p.left_outside w (k.subword (.left e))),
    fun _ w => d (p.right_outside w (k.subword (.left e)))⟩

end Triple

end
end WeakUnits.Cells.Plane
