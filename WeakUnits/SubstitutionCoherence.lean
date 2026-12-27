module
public import WeakUnits.OccurrenceAssembly

@[expose] public section

/-! # Coherence of the occurrence maps for iterated lower substitutions -/

namespace WeakUnits.Rewriting.Marked
open Axis Colour

variable {P : Rules} {Z : Three P}

namespace Assembly
variable {x y z t : Assembly Z} {f g : x.Event → y.Event}

theorem source_and_names (e : x.arrow.src = y.arrow.src)
    (h : Identifies x.record y.record f) : x.arrow = y.arrow := by
  obtain ⟨a,ha,u⟩ := x.realizes.rep
  obtain ⟨b,hb,v⟩ := y.realizes.rep
  rw [ha,hb] at e ⊢
  refine Cell3.eq.mpr ⟨e,?_⟩
  rw [u,v]
  simpa only [plain_repaint] using (Reach.forget h)

theorem transport {d : Axis} {v : z.Event → t.Event} (e : Fits d x z) (k : Fits d y t)
    (a : x.arrow = y.arrow) (b : z.arrow = t.arrow)
    (h : Identifies x.record y.record f) (g : Identifies z.record t.record v) :
    Identifies (join d x z e).record (join d y t k).record (Sum.map f v) := by
  change Identifies _ (d.packed t.arrow.src y.arrow.dst y.record t.record) _
  rw [← a,← b]
  exact Identifies.product x.realizes z.realizes (a.symm ▸ y.realizes)
    (b.symm ▸ t.realizes) e h g

theorem Change.sound (m : Change x y f) :
    x.arrow = y.arrow ∧ Identifies x.record y.record f := by
  induction m with
  | @rename x y e f u =>
    have w : Identifies x.record y.record f := by
      rcases u with h|h
      · exact h ▸ Reach.refl _
      · exact Reach.step h
    exact ⟨source_and_names e w,w⟩
  | assoc x y z d e g =>
    exact ⟨Axis.assoc e g,regrouping x.realizes y.realizes z.realizes e g⟩
  | middle x y z t e g =>
    exact ⟨Axis.middle e g,transposing x.realizes y.realizes z.realizes t.realizes e g⟩
  | left d x => exact ⟨d.left _,remove_left x.realizes d⟩
  | right d x => exact ⟨d.right _,remove_right x.realizes d⟩
  | merge d a b e => exact ⟨lower_id _ e,idle_merge e _⟩
  | @under x y z t d e g _ _ _ _ r s =>
    refine ⟨?_,transport e g r.1 s.1 r.2 s.2⟩
    change d.lower x.arrow y.arrow = d.lower z.arrow t.arrow
    rw [r.1,s.1]
  | thenDo _ _ r s => exact ⟨r.1.trans s.1,r.2.trans s.2⟩
  | @undo x y f g _ n r =>
    obtain ⟨v,u,_,q⟩ := r.2.inverse x.realizes (r.1.symm ▸ y.realizes)
    have a : g = v := funext fun j => by simpa only [q] using n (v j)
    exact ⟨r.1.symm,a.symm ▸ u⟩

theorem Change.coherent (m : Change x y f) (n : Change x y g) : f = g :=
  Identifies.unique x.realizes.enum y.realizes.enum m.sound.2 n.sound.2

theorem Change.no_permutation {v : x.Event → x.Event} (m : Change x x v) : v = id :=
  Identifies.unique x.realizes.enum x.realizes.enum m.sound.2 (.refl _)

end Assembly

end WeakUnits.Rewriting.Marked
