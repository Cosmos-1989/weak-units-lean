module
public import WeakUnits.SuccessiveDisplacements

@[expose] public section

/-! # Interchange when the distinguished operation lies below the row boundary -/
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

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

variable {s : Pivot G} {p q r t u₁ u₂ w₁ w₂ p₁ p₂ q₁ q₂ r₁ r₂ : Display G}
open Adjoin

theorem Rise.prepend (i : Vt x y z) (j : Vt a b c) (k : H z c w)
    (l : H x a u) (m : H y b v) (n : Vt u v w)
    (g : Subword w s.word) (t : s.active b) (r : s.Rise a b c p q d)
    (h : s.Prepend y p p₁) (f : s.Rise u v w p₁ q₁ e) : s.Prepend z q q₁ := by
  have a' := t.up (.right j)
  have b' := s.left_plain k g a'
  have eq : s.depthAt w = s.depthAt c := height_right k s.protectedPair.simple g a'
  have eq' : s.depthAt v = s.depthAt b :=
    height_right m s.protectedPair.simple ((Subword.right n).trans g) t
  obtain ⟨X,F,j₁,j₂,r₁⟩ := r.rows
  obtain ⟨Y,T,v₁,v₂,r₂⟩ := f.rows
  obtain ⟨Z,e₁,e₂⟩ := j₁.prepend l
  obtain ⟨d',h₁,h₂⟩ := Outer.bridge i b'
  obtain ⟨C,Q,b₁,u₁,u₂⟩ := r₁.prepend e₁ h.frame (b'.down (.left i)) h₁
  rw [eq,eq'] at r₂
  cases b₁.aligned.rigid (widths E) r₂.aligned e₂ v₁
  obtain ⟨a₀,a₁⟩ := b₁.unique r₂
  rw [a₀,← (beyond _ i b').1] at u₁
  rw [a₁] at u₂
  exact ⟨u₁,h₂.exchange (by decide) r.rest (u₂.product j₂ v₂) h.rest f.rest⟩

theorem Rise.append (i : Vt x y z) (j : Vt a b c) (k : H c z w)
    (l : H a x u) (m : H b y v) (n : Vt u v w)
    (g : Subword w s.word) (t : s.active b) (r : s.Rise a b c p q d)
    (h : s.Append p y p₁) (f : s.Rise u v w p₁ q₁ e) : s.Append q z q₁ := by
  have a' := t.up (.right j)
  have b' := s.right_plain k g a'
  have eq : s.depthAt w = s.depthAt c := height_left k s.protectedPair.simple g a'
  have eq' : s.depthAt v = s.depthAt b :=
    height_left m s.protectedPair.simple ((Subword.right n).trans g) t
  obtain ⟨X,F,j₁,j₂,r₁⟩ := r.rows
  obtain ⟨Y,T,v₁,v₂,r₂⟩ := f.rows
  obtain ⟨Z,e₁,e₂⟩ := j₁.append l
  obtain ⟨d',h₁,h₂⟩ := Outer.bridge i b'
  obtain ⟨C,Q,b₁,u₁,u₂⟩ := r₁.append e₁ h.frame (b'.down (.left i)) h₁
  rw [eq,eq'] at r₂
  cases b₁.aligned.rigid (widths E) r₂.aligned e₂ v₁
  obtain ⟨a₀,a₁⟩ := b₁.unique r₂
  rw [a₀,← (beyond _ i b').1] at u₁
  rw [a₁] at u₂
  exact ⟨u₁,r.rest.exchange (by decide) h₂ (u₂.product j₂ v₂) h.rest f.rest⟩

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
