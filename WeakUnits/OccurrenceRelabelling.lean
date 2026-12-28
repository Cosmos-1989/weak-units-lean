module
public import WeakUnits.IntrinsicProductOrder
public import WeakUnits.Pairing

@[expose] public section

/-! # Substitution of named occurrences is exactly transport of readings and their cuts -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {I J : Type} {a : Cell3 Z}
    {p : Script Z I} {q : Script Z J} {f : I → J}

theorem same_occurrences [DecidableEq I] [DecidableEq J] (h : Realizes p a)
    (k : Realizes q a) :
    Identifies p q f ↔ Relabels h.events k.events f := by
  constructor
  · intro u
    have l : h.events.run (labels p) (plain p) := ⟨p,.refl _,rfl,rfl⟩
    intro s v m
    exact relabels_of_run (F := k.events) (f := f) l
      ⟨repaint f p,u.symm,plain_repaint _ _,labels_repaint _ _⟩ m
  intro g
  have l : h.events.run (labels p) (plain p) := ⟨p,.refl _,rfl,rfl⟩
  obtain ⟨t,r,e,v⟩ := g l
  have b : repaint f p = t :=
    eq_of_parts ((labels_repaint f p).trans v.symm) ((plain_repaint f p).trans e.symm)
  rw [Identifies,b]
  exact r.symm

theorem Identifies.cuts [DecidableEq I] [DecidableEq J] (h : Realizes p a)
    (k : Realizes q a) (m : Identifies p q f) {b c : Cell3 Z} {x y}
    (l : Split (top3 Z) h.events b c x) (r : Split (top3 Z) k.events b c y) :
    y ∘ f = x :=
  Relabels.split (top3 Z) ((same_occurrences h k).mp m) l r

end WeakUnits.Rewriting.Marked
