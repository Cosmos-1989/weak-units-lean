module
public import WeakUnits.UniqueWireDiagrams

@[expose] public section

/-! # A horizontal cut separates every pair of opposite input wires -/
namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}

theorem fixed_along {a b : Name} {χ : Name → Prop} (h : ∀ ⦃r s⦄, P r s → χ r = χ s)
    (p : Obstruction.Route P a b) : χ a = χ b := by
  induction p with
  | start => rfl
  | next _ e ih => exact ih.trans (h e)
  | prev _ e ih => exact ih.trans (h e).symm

theorem Flow.opposite {u v w : Tile (Tagged G)} (h : Flow D w l m)
    (sep : Separate l) (p : H u v w) {i j : Nat}
    (a : i < D.len u.src) (b : D.len u.src ≤ j) (c : j < l.length) :
    ¬ Nonempty (Obstruction.Route (adjacent D w) (atWire l i) (atWire l j)) := by
  obtain ⟨L,R,M,S,rfl,rfl,f,g⟩ := h.tensor p
  rw [← f.widths.1] at a b
  obtain ⟨t,o,_⟩ := List.pairwise_append.mp sep
  have east (α) (k : vertex D v α) := fun z => disjoint sep (a := α) z (g.roots o k)
  have e : constantOn D w (Below L) := by
    intro α β k
    rcases (joined p).mp k with k|k
    · exact propext ⟨fun _ => f.roots t (endpoints k).2,fun _ => f.roots t (endpoints k).1⟩
    exact propext ⟨fun z => (east α (endpoints k).1 z).elim,
      fun z => (east β (endpoints k).2 z).elim⟩
  rw [left a,right b]
  rintro ⟨r⟩
  rw [List.length_append] at c
  have l : Below L (atWire L i) := ⟨_,inside a,List.prefix_refl _⟩
  have q : Below R (atWire R (j-L.length)) := ⟨_,inside (by omega),List.prefix_refl _⟩
  exact disjoint sep ((fixed_along (χ := Below L) e r).mp l) q

theorem no_crossing (d : Draw D x (roots D x) m P) (p : H y z x) {i j : Nat}
    (a : i < D.len y.src) (b : D.len y.src ≤ j) (c : j < D.len x.src) :
    ¬ Nonempty (Obstruction.Route P (atWire (roots D x) i) (atWire (roots D x) j)) := by
  rw [d.recovers]
  obtain ⟨o,h⟩ := Flow.top D x
  have w : ∃ q, (decorate D G).run x (roots D x) q (label D x) :=
    ⟨_,(assigned D x).choose_spec.choose_spec⟩
  obtain ⟨_,t⟩ := w
  rw [(decorate D G).tensor p] at t
  have k : ∃ u v, H u v (label D x) ∧ u.src = y.src := by
    generalize roots D x = l at t
    obtain ⟨r,_,e⟩ := t
    exact ⟨_,_,e,(((decorate D G).rigid y).shape r).1⟩
  obtain ⟨u,v,e,g⟩ := k
  exact h.opposite (apart [] _) e (by rwa [g]) (by rwa [g]) (by rwa [roots,size])

end WeakUnits.Cells.Plane.Ports
