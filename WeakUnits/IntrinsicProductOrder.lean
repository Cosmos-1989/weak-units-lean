module
public import WeakUnits.CompleteSubstitution

@[expose] public section

/-! # The natural order isomorphism for any two lower factors -/

namespace WeakUnits.Rewriting.Marked
open Axis Colour

variable {P : Rules} {Z : Three P}

namespace Assembly
variable {x y z t : Assembly Z} {f g : x.Event → y.Event}

/-- Compatibility with changes inside the slots and a change of the outside reading. -/
theorem natural {d : Axis} {w w' : Assembly Z} {i : x.Event → z.Event}
    {j : y.Event → t.Event} {v : w.Event → w'.Event}
    {e : Fits d x y} {g : Fits d z t} {f : x.Event ⊕ y.Event → w.Event}
    {k : z.Event ⊕ t.Event → w'.Event}
    (a : Change x z i) (b : Change y t j) (c : Change w w' v)
    (h : Change (join d x y e) w f) (l : Change (join d z t g) w' k) :
    v ∘ f = k ∘ Sum.map i j :=
  (h.thenDo c).coherent ((Change.under d e g a b).thenDo l)

/-- Lemma 3.3 in arbitrary presentations. The unique identification
is the same along every finite string of local substitution laws. -/
theorem lemma_3_3 [DecidableEq x.Event] [DecidableEq y.Event] [DecidableEq z.Event]
    {d : Axis} (e : Fits d x y) (v : d.lower x.arrow y.arrow = z.arrow) :
    (x.arrow.count = 0 → ∀ _ : x.Event, False) ∧
    (y.arrow.count = 0 → ∀ _ : y.Event, False) ∧
    ∃ (f : x.Event ⊕ y.Event → z.Event) (g : z.Event → x.Event ⊕ y.Event),
      Change (join d x y e) z f ∧ Change z (join d x y e) g ∧
      (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
      (∀ i j, before z.record (f i) (f j) ↔
        sumOrder (before x.record) (before y.record) i j) ∧
      (∀ v, Change (join d x y e) z v → v = f) ∧
        ∀ u, Change z (join d x y e) u → u = g := by
  obtain ⟨f,m,w⟩ := (change_iff (join d x y e) z).mp v
  letI : DecidableEq (join d x y e).Event := inferInstanceAs (DecidableEq (x.Event ⊕ y.Event))
  obtain ⟨⟨g,h,i,j⟩,k⟩ := m.order
  refine ⟨no_name x.realizes,no_name y.realizes,f,g,m,h,i,j,?_,w,fun _ a => a.coherent h⟩
  intro u v
  exact (k u v).trans (by rw [← (Axis.order_product e x.realizes y.realizes).2]; rfl)

end Assembly

end WeakUnits.Rewriting.Marked
