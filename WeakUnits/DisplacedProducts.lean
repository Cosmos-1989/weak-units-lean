module
public import WeakUnits.ExtractedFrame
public import WeakUnits.SlidingPadding

@[expose] public section

/-! # The actual labels before, after and between displaced cuts -/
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

open Stage Panel

def head (s : Pivot G) (a : Tile G) : Stage (Adjoin G) :=
  match s.extract a with
  | some p => cell p.value
  | none => blank

def rest (s : Pivot G) (a : Tile G) : Tile (Adjoin G) :=
  match s.extract a with
  | some p => p.rest
  | none => s.subst.act a

def Moves (s : Pivot G) (a b : Tile G) (d : Tile (Adjoin G)) :=
  ∃ c p q, Vt a b c ∧ s.extract b = some p ∧ s.extract c = some q ∧ s.Rise a b c p q d

open Classical in
def between (s : Pivot G) (a b : Tile G) :=
  if h : ∃ d, s.Moves a b d then h.choose else s.rest a

theorem advances (k : Vt a b c) (h : Subword c s.word) (g : s.extract b = some p)
    (i : s.extract c = some q) : s.Rise a b c p q (s.between a b) := by
  obtain ⟨d,r⟩ := displacement k h g i
  have t : ∃ d, s.Moves a b d := ⟨d,c,p,q,k,g,i,r⟩
  rw [between,dite_eq_left t]
  obtain ⟨x,u,v,k',gu,iv,a'⟩ := t.choose_spec
  cases k.unique k'
  cases Option.some.inj (g.symm.trans gu)
  cases Option.some.inj (i.symm.trans iv)
  exact a'

theorem stationary (a : Tile G) (h : Subword b s.word) (u : ¬ s.active b) :
    s.between a b = s.rest a := by
  rw [between,dite_eq_right]
  rintro ⟨_,_,_,_,_,k,_⟩
  rw [(correct h).absent u] at k
  contradiction

theorem reads (h : s.extract a = some p) : s.head a = cell p.value ∧ s.rest a = p.rest := by
  rw [head,rest,h]
  exact ⟨rfl,rfl⟩

theorem skips (h : Subword a s.word) (k : ¬ s.active a) :
    s.head a = blank ∧ s.rest a = s.subst.act a := by
  rw [head,rest,(correct h).absent k]
  exact ⟨rfl,rfl⟩

theorem nontrivial (h : Subword a s.word) (k : s.active a) : s.head a ≠ blank := by
  obtain ⟨_,i,_⟩ := occurrence h k
  rw [(reads i).1]
  intro; contradiction

theorem total (h : Subword a s.word) :
    mul (s.head a) (cell (s.rest a)) = cell (s.subst.act a) := by
  by_cases t : s.active a
  · obtain ⟨_,u,v⟩ := occurrence h t
    rw [(reads u).1,(reads u).2,Stage.down v.cut]
  rw [(skips h t).1,(skips h t).2]
  rfl

theorem fixed (k : Vt a b c) (h : Subword c s.word) (r : s.head c = blank) :
    s.head b = blank := by
  have v : ¬ s.active b := fun e => nontrivial h (e.up (.right k)) r
  exact (skips ((Subword.right k).trans h) v).1

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
