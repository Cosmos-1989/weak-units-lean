module
public import WeakUnits.DisplacedProducts

@[expose] public section

/-! # The label equations at every vertical subdivision of the original word -/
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

theorem unchanged (k : Vt a b c) (h : Subword c s.word) (t : ¬ s.active b) :
    s.head c = s.head a ∧ Vt (s.rest a) (s.rest b) (s.rest c) := by
  have l := (Subword.left k).trans h
  have r := (Subword.right k).trans h
  rw [(skips r t).2]
  by_cases e : s.active a
  · obtain ⟨p,f,u⟩ := occurrence l e
    obtain ⟨q,g,v⟩ := occurrence h (e.up (.left k))
    have j := transport k h f g
    have w : s.depthAt c = s.depthAt a := height_down k s.protectedPair.simple h e
    have y := v.assembled
    rw [w,j.frame] at y
    rw [(reads f).1,(reads f).2,(reads g).1,(reads g).2]
    exact ⟨congrArg cell (y.unique u.assembled),j.rest⟩
  have d : ¬ s.active c := fun i => ((present_sum k).mp i).elim e t
  rw [(skips l e).1,(skips l e).2,(skips h d).1,(skips h d).2]
  exact ⟨rfl,s.subst.products k⟩

theorem extend (k : Vt a b c) (h : Subword c s.word) :
    mul (cell (s.subst.act a)) (s.head b) = mul (s.head c) (cell (s.between a b)) := by
  have r := (Subword.right k).trans h
  by_cases t : s.active b
  · obtain ⟨_,f,u⟩ := occurrence r t
    obtain ⟨_,g,v⟩ := occurrence h (t.up (.right k))
    obtain ⟨_,i,j⟩ := (advances k h f g).square u v
    rw [(reads f).1,(reads g).1,Stage.down i,Stage.down j]
  rw [(skips r t).1,(unchanged k h t).1,stationary a r t,total ((Subword.left k).trans h)]
  rfl

theorem close (k : Vt a b c) (h : Subword c s.word) :
    Vt (s.between a b) (s.rest b) (s.rest c) := by
  have r := (Subword.right k).trans h
  by_cases t : s.active b
  · obtain ⟨_,f,_⟩ := occurrence r t
    obtain ⟨_,g,_⟩ := occurrence h (t.up (.right k))
    rw [(reads f).2,(reads g).2]
    exact (advances k h f g).rest
  rw [stationary a r t]
  exact (unchanged k h t).2

theorem compose (i : Vt a b u) (j : Vt b c v) (k : Vt a v z) (h : Subword z s.word) :
    Vt (s.between a v) (s.between b c) (s.between u c) := by
  have l := i.unassoc j k
  have v' := (Subword.right k).trans h
  have c' := (Subword.right l).trans h
  have u' := (Subword.left l).trans h
  by_cases t : s.active c
  · obtain ⟨_,e,_⟩ := occurrence c' t
    obtain ⟨_,f,_⟩ := occurrence v' (t.up (.right j))
    obtain ⟨_,g,_⟩ := occurrence h (t.up (.right l))
    obtain ⟨_,p,r⟩ := Rise.compose i (advances k h f g) (advances j v' e f)
    rw [← (r.unique (advances l h e g)).2]
    exact p
  rw [stationary b c' t,stationary u c' t]
  by_cases w : s.active b
  · obtain ⟨_,e,_⟩ := occurrence ((Subword.right i).trans u') w
    obtain ⟨_,f,_⟩ := occurrence v' (w.up (.left j))
    have q := w.up (.right i)
    obtain ⟨_,g,_⟩ := occurrence u' q
    obtain ⟨_,m,_⟩ := occurrence h (q.up (.left l))
    have d := (advances i u' e g).push i j l h w (transport l h g m) (transport j v' e f)
    rw [← (d.unique (advances k h f m)).2]
    exact close i u'
  have q : ¬ s.active v := fun p => ((present_sum j).mp p).elim w t
  rw [stationary a v' q,← stationary a ((Subword.right i).trans u') w]
  exact close i u'

def tileSlide (s : Pivot G) : TileSlide s.subst s.word where
  head := s.head
  rest := s.rest
  between := s.between
  start := nontrivial (.refl _) s.connected
  after := fixed
  total := total
  extend := extend
  close := close
  compose := compose

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
