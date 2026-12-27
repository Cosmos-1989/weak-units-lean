module
public import WeakUnits.RealizationLabels

@[expose] public section

/-! # Representatives and detection of equality in individual strict fibres -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}
open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}

/-- The second assertion is only required in top dimension. -/
structure Lists (s : Prop) (l : I → K.obj 0) : Prop where
  onto : ∀ t, ∃ i, K.cls (l i) = K.cls t
  one : s → ∀ i j, K.cls (l i) = K.cls (l j) → i = j

theorem Lists.send {l : I → K.obj 0} (c : Lists s l) {f : Map K L} (h : HEquiv f) :
    Lists s (fun i => f.app (l i)) where
  onto t := by
    obtain ⟨a,p⟩ := h.onto t
    obtain ⟨i,q⟩ := c.onto a
    exact ⟨i,(congrArg f.components q).trans p⟩
  one k i j a := c.one k i j (h.one a)

structure Census (s : Prop) (p : Map K L) (z : L.obj 0) (v : I → K.obj 0) : Prop where
  covers : Covers p z v
  separates : s → Separates p v

namespace Census
variable {p : Map K L} {z : L.obj 0} {v : I → K.obj 0}

abbrev lift (c : Census s p z v) (i : I) : (fibre p z).toSimp.obj 0 :=
  ⟨v i,(c.covers.over i).trans (L.constant_zero _).symm⟩

theorem lists (c : Census s p z v) : Lists s c.lift where
  onto t := by
    obtain ⟨i,h⟩ := c.covers.onto t.val (Eq.trans t.property (L.constant_zero _))
    exact ⟨i,to_fibre h.symm⟩
  one k i j e := c.separates k i j (from_fibre e)

theorem of_lists {l : I → (fibre p z).toSimp.obj 0} (a : Lists s l)
    (b : ∀ i, (l i).val = v i) : Census s p z v where
  covers := {
    over := fun i => (congrArg p.app (b i).symm).trans
      (Eq.trans (l i).property (L.constant_zero _))
    onto := by
      intro y e
      let t : (fibre p z).toSimp.obj 0 := ⟨y,e.trans (L.constant_zero _).symm⟩
      obtain ⟨i,h⟩ := a.onto t
      exact ⟨i,(congrArg (fun x => Rel p y x) (b i)).mp (from_fibre h.symm)⟩ }
  separates := by
    intro k i j h
    apply a.one k i j
    apply to_fibre
    rw [b,b]
    exact h

theorem send {q : Map P Q} {t : Q.obj 0} {u : I → P.obj 0} (c : Census s p z v)
    {f : Map (fibre p z).toSimp (fibre q t).toSimp} (h : HEquiv f)
    (b : ∀ i, (f.app (c.lift i)).val = u i) : Census s q t u :=
  of_lists (c.lists.send h) b

theorem components (c : Census s p z v) : FixedCells.Covers p z v := by
  intro t
  obtain ⟨y,rfl⟩ := Quotient.exists_rep t
  obtain ⟨i,h⟩ := c.lists.onto y
  exact ⟨i,c.lift i,rfl,h⟩

end Census

end Classified

end
end WeakUnits.Theta.Indexed
