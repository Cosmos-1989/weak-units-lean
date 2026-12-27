module
public import WeakUnits.DisplayNeighbours

@[expose] public section

/-! # The label between displaced cuts is unique and composes over triples -/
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

theorem Rise.unique (k : s.Rise a b c p q d) (w : s.Rise a b c p r e) :
    q.frame = r.frame ∧ d = e := by
  obtain ⟨_,_,l,h,u⟩ := k.rows
  obtain ⟨_,_,m,t,v⟩ := w.rows
  cases u.aligned.rigid (widths E) v.aligned l m
  obtain ⟨g,i⟩ := u.unique v
  cases i
  exact ⟨g,h.unique t⟩

theorem Rise.square (k : s.Rise a b c p q d) (g : s.Good b p) (f : s.Good c q) :
    ∃ e, Vt (s.subst.act a) p.value e ∧ Vt q.value d e := by
  obtain ⟨_,_,u,t,v⟩ := k.rows
  obtain ⟨_,m,n⟩ := v.square
  obtain ⟨_,a'⟩ := m.from_top (u.image _)
  exact ⟨_,m.total (u.image _) g.assembled a',n.total f.assembled t a'⟩

theorem Rise.equal (k : s.Rise a b c p q d) (w : s.Rise a b c p r e)
    (g : s.Good c q) (f : s.Good c r) : q = r := by
  obtain ⟨i,rfl⟩ := k.unique w
  exact g.equal f i (k.rest.unique w.rest)

theorem Rise.compose (h : Vt a b u) (k : s.Rise a v w q r d) (j : s.Rise b c v p q e) :
    ∃ g, Vt d e g ∧ s.Rise u c w p r g := by
  obtain ⟨_,_,a₁,h₁,t⟩ := k.rows
  obtain ⟨_,_,a₂,h₂,z⟩ := j.rows
  obtain ⟨_,_,X,Y,f⟩ := t.compose z
  obtain ⟨_,l,b⟩ := v_reverse j.rest k.rest
  exact ⟨_,l,⟨_,_,X.join a₁ a₂ h,Y.join h₁ h₂ l,f⟩,b⟩

theorem Push.compose (h : Vt a b c) (k : s.Push a p q) (j : s.Push b q r) : s.Push c p r :=
  ⟨j.frame.trans k.frame,k.rest.assoc j.rest (s.subst.products h)⟩

theorem Rise.push (h : Vt a b u) (k : Vt b c v) (f : Vt u c w) (g : Subword w s.word)
    (t : s.active b) (l : s.Rise a b u p q d) (j : s.Push c q r)
    (e : s.Push c p p₁) : s.Rise a v w p₁ r d := by
  have i : s.depthAt w = s.depthAt u :=
    height_down f s.protectedPair.simple g (t.up (.right h))
  have y : s.depthAt v = s.depthAt b :=
    height_down k s.protectedPair.simple ((Subword.right (h.assoc f k)).trans g) t
  obtain ⟨_,_,p',q',a'⟩ := l.rows
  refine ⟨⟨_,_,p',q',?_⟩,l.rest.assoc j.rest e.rest⟩
  rw [i,y,e.frame,j.frame]
  exact a'

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
