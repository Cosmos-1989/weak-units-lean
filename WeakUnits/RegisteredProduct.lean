module
public import WeakUnits.CanonicalOccurrences

@[expose] public section

/-! # One order isomorphism for both the occurrences and the partition comparison -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {X Y : Assembly Z} {f : X.Event → Y.Event}

variable {c : Cell3 Z}

/-- A single correspondence respecting histories, the order and every
simultaneous cut of the two input arrows. -/
structure ProductOrder (e : d.Fits a.src b.src) (c : Cell3 Z)
    (f : Event a ⊕ Event b → Event c) : Prop where
  changes : Change (combined e) (display c) f
  bijective : Function.Injective f ∧ Function.Surjective f
  disjoint : ∀ i j, order c (f i) (f j) ↔ sumOrder (order a) (order b) i j
  cuts : ∀ i : Pair a, ∀ j : Pair b, ∃ k : Pair c,
    k.left = d.lower i.left j.left ∧ k.right = d.lower i.right j.right ∧
    k.mark ∘ f = Sum.elim i.mark j.mark

theorem product_order (e : d.Fits a.src b.src) (u : d.lower a b = c) :
    ProductOrder e c (indexAt (combined e) c u) := by
  subst c
  have m := changes (combined e) (d.lower a b) rfl
  obtain ⟨F,q⟩ := pairing_of_change e m
  rw [← q]
  refine ⟨change_of_pairing e F,⟨F.name_injective,F.all⟩,F.order,?_⟩
  intro i j
  exact ⟨⟨_,_,F.seq i j⟩,rfl,rfl,funext (F.mark i j)⟩

theorem product_unique (e : d.Fits a.src b.src) (u : d.lower a b = c) :
    ∃ f, ProductOrder e c f ∧ ∀ g, Change (combined e) (display c) g → g = f :=
  ⟨_,product_order e u,fun _ v => v.coherent (changes _ _ _)⟩

theorem normalized (e : d.Fits a.src b.src)
    (F : (spaceBook Z).Pairing d.lower a b) :
    ProductOrder e (d.lower a b) F.name := by
  have w := product_order e (c := d.lower a b) rfl
  exact (w.changes.coherent (change_of_pairing e F)) ▸ w

end Register
end
end WeakUnits.Rewriting.Marked
