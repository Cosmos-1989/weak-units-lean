module
public import WeakUnits.OuterMovement

@[expose] public section

/-! # Displacement on a flank commutes with adding a plain neighbouring column -/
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

namespace Outer
open Adjoin
variable {p q s d₁ d₂ e₁ e₂ g₁ g₂ h₁ h₂ v₁ v₂ : Flank (Adjoin G)}

theorem bridge (h : Vt a b c) (r : Plain R c) :
    ∃ d, Vt (later R a) (inlet R b) d ∧ Vt d (later R b) (later R c) := by
  obtain ⟨_,p,q⟩ := v_reverse (peeled R (r.down (.right h))) (beyond R h r).2
  exact ⟨_,p,q⟩

theorem prepend (u : Outer R l p q s) (v : Plain R a)
    (h : MoreLeft a l r) (j : MoreLeft e p d₁) (k : Vt (later R a) e d) :
    ∃ q' s', Outer R r d₁ q' s' ∧ MoreLeft (inlet R a) q q' ∧ MoreLeft d s s' := by
  cases u with
  | nil =>
    cases h; cases j
    exact ⟨_,_,.add v k,.one _,.one _⟩
  | add w r =>
    cases h with
    | add h =>
      cases j with
      | add j =>
        have t := plain_product h v w
        have i := alongside R h t
        obtain ⟨_,l⟩ := column k r i.2
        exact ⟨_,_,.add t (k.interchange (by decide) r l i.2 j),.add i.1,.add l⟩

theorem append (u : Outer R l p q s) (v : Plain R a)
    (h : MoreRight l a r) (j : MoreRight p e d₁) (k : Vt (later R a) e d) :
    ∃ q' s', Outer R r d₁ q' s' ∧ MoreRight q (inlet R a) q' ∧ MoreRight s d s' := by
  cases u with
  | nil =>
    cases h; cases j
    exact ⟨_,_,.add v k,.one _,.one _⟩
  | add w r =>
    cases h with
    | add h =>
      cases j with
      | add j =>
        have t := plain_product h w v
        have i := alongside R h t
        obtain ⟨_,l⟩ := column r k i.2
        exact ⟨_,_,.add t (r.interchange (by decide) k l i.2 j),.add i.1,.add l⟩

end Outer

end Ribbon

end
end WeakUnits.Cells.Plane
