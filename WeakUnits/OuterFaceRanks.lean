module
public import WeakUnits.OuterCharacteristic

@[expose] public section

/-! # Determining the intersection of a face with the earlier stages -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Faces
variable {d j : Nat}

theorem old {s} (c : cells m n s) (t : (row (n+2)).pt p k) (d : ¬ Full t) :
    Before (initial m) (cells m) n (s.app t) := by
  obtain ⟨u,h,l,rfl⟩ := c
  obtain ⟨i,g,w⟩ := nonfull d
  by_cases z : i.val = 1
  · apply avoids
    intro j e
    change (u.app (t.app j)).val = 1 at e
    have y := h.lower (t.app j)
    have a := h.fixed (t.app j) (by omega)
    exact w j (by omega)
  cases n with
  | zero =>
    refine .inl ⟨⟨_,.inl fun j => ?_⟩,rfl⟩
    have := w j
    change 0 ≤ (u.app (t.app j)).val ∧ (u.app (t.app j)).val ≤ 0+1
    exact ⟨Nat.zero_le _,(h.small _).mpr (by omega)⟩
  | succ n =>
    obtain ⟨y,rfl⟩ := factor i w
    have a := (skip (i := i) (by omega)).comp h
    exact .inr ⟨n,by omega,chart a (by omega),⟨_,a,by omega,rfl⟩,y,rfl⟩

theorem fresh {s} (c : cells m n s) (t : (row (n+2)).pt p k) (d : Full t) :
    ¬ Before (initial m) (cells m) n (s.app t) := by
  obtain ⟨u,h,l,rfl⟩ := c
  rintro (⟨x,r⟩|⟨j,p,b,⟨v,a,_,rfl⟩,y,r⟩)
  · have w : x.val = t.comp u := congrArg Subtype.val r
    rcases x.property with f|f
    · obtain ⟨j,z⟩ := d ⟨2,by omega⟩ (show 0 < 2 by decide)
      have e : (u.app (t.app j)).val ≤ 1 :=
        (congrArg (fun v => (Delta.app v j).val) w) ▸ (f j).2
      have g : (t.app j).val = 2 := congrArg Fin.val z
      have := h.lower (t.app j)
      omega
    obtain ⟨j,z⟩ := d ⟨1,by omega⟩ (show 0 < 1 by decide)
    have g : (t.app j).val = 1 := congrArg Fin.val z
    exact f j ((congrArg (fun v => (Delta.app v j).val) w).trans
      ((h.fixed _ (by omega)).trans g))
  obtain ⟨_,b,_⟩ := contains (s := t) (t := y) h a d (congrArg Subtype.val r.symm)
  have := b.bound
  omega

end Faces

end Pin

end MG

end
end WeakUnits.Rezk.Kan
