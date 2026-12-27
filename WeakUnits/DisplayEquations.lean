module
public import WeakUnits.DisplacementInterchange

@[expose] public section

/-! # The horizontal equations and interchange above the row boundary -/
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

theorem Push.equal (h : s.Push a p q) (k : s.Push a p r)
    (u : s.Good b q) (v : s.Good b r) : q = r :=
  u.equal v (h.frame.trans k.frame.symm) (h.rest.unique k.rest)

theorem Prepend.equal (h : s.Prepend a p q) (k : s.Prepend a p r)
    (u : s.Good b q) (v : s.Good b r) : q = r :=
  u.equal v (h.frame.unique k.frame) (h.rest.unique k.rest)

theorem Append.equal (h : s.Append p a q) (k : s.Append p a r)
    (u : s.Good b q) (v : s.Good b r) : q = r :=
  u.equal v (h.frame.unique k.frame) (h.rest.unique k.rest)

theorem Prepend.compose (h : H a b c) (u : Plain s.padding c)
    (v : s.Prepend b p q) (t : s.Prepend a q r) : s.Prepend c p r :=
  ⟨v.frame.assoc (alongside _ h u).1 t.frame,(alongside _ h u).2.unassoc v.rest t.rest⟩

theorem Append.compose (h : H a b c) (u : Plain s.padding c)
    (v : s.Append p a q) (t : s.Append q b r) : s.Append p c r :=
  ⟨v.frame.assoc (alongside _ h u).1 t.frame,v.rest.assoc t.rest (alongside _ h u).2⟩

theorem middle (u : s.Prepend a p q) (v : s.Append q c r) (w : s.Append p c q₁)
    (t : s.Prepend a q₁ r₁) (i : s.Good x r) (j : s.Good x r₁) : r = r₁ :=
  i.equal j (Triple.commute u.frame v.frame w.frame t.frame)
    ((u.rest.assoc v.rest w.rest).unique t.rest)

theorem Push.prepend (h : Vt a b c) (k : H b y v) (l : Plain s.padding c)
    (u : s.Push y p q) (t : s.Prepend a p p₁) (g : s.Push v p₁ q₁) : s.Prepend c q q₁ := by
  have r := beyond _ h l
  refine ⟨?_,r.2.exchange (by decide) u.rest t.rest (s.subst.products k) g.rest⟩
  rw [r.1,u.frame,g.frame]
  exact t.frame

theorem Push.append (h : Vt a b c) (k : H y b v) (l : Plain s.padding c)
    (u : s.Push y p q) (t : s.Append p a p₁) (g : s.Push v p₁ q₁) : s.Append q c q₁ := by
  have r := beyond _ h l
  refine ⟨?_,u.rest.exchange (by decide) r.2 t.rest (s.subst.products k) g.rest⟩
  rw [r.1,u.frame,g.frame]
  exact t.frame

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
