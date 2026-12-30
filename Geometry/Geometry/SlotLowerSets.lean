module
public import Geometry.LowerSetJoin

@[expose] public section

/-! # Lower sets of the induced order of events in a slot -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
abbrev Local (K : Book M) (a : C) (P : K.E a → Prop) :=
  {i : Events K a // P i.name}

abbrev Cuts (K : Book M) (a : C) (P : K.E a → Prop) := LowerSet (Local K a P)

def bits (u : Cuts K a P) (i : K.E a) : Bool := by
  classical
  exact decide (∃ h : P i, (⟨⟨i⟩,h⟩ : Local K a P) ∈ u)

theorem bit (u : Cuts K a P) (i : K.E a) :
    bits u i = true ↔ ∃ h : P i, (⟨⟨i⟩,h⟩ : Local K a P) ∈ u := by
  classical
  exact decide_eq_true_iff

theorem marked (u : Cuts K a P) (x : Local K a P) : bits u x.val.name = true ↔ x ∈ u :=
  (bit _ _).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem included (u v : Cuts K a P) : Included (bits u) (bits v) ↔ u ≤ v := by
  refine ⟨fun h => LowerSet.coe_subset_coe.mp ?_,?_⟩
  · intro x e
    exact (marked v x).mp (h _ ((marked u x).mpr e))
  intro h i t
  obtain ⟨s,g⟩ := (bit u i).mp t
  exact (bit v i).mpr ⟨s,LowerSet.coe_subset_coe.mpr h g⟩

theorem inj : Function.Injective (bits (K := K) (a := a) (P := P)) := by
  intro u v e
  exact le_antisymm ((included _ _).mp (by rw [e]; exact fun _ => id))
    ((included _ _).mp (by rw [e]; exact fun _ => id))

theorem interior (u : Cuts K a P) :
    Across P (bits u) ↔ u ∈ Set.Ioo ⊥ ⊤ := by
  constructor
  · rintro ⟨⟨x,h,e⟩,⟨y,k,f⟩⟩
    have hx := (marked u ⟨⟨x⟩,h⟩).mp e
    have hy : (⟨⟨y⟩,k⟩ : Local K a P) ∉ u :=
      fun t => Bool.false_ne_true (f.symm.trans ((marked u ⟨⟨y⟩,k⟩).mpr t))
    exact ⟨bot_lt_iff_ne_bot.mpr (fun t => LowerSet.notMem_bot (t ▸ hx)),
      lt_top_iff_ne_top.mpr (fun t => hy (t.symm ▸ LowerSet.mem_top))⟩
  · rintro ⟨b,t⟩
    obtain ⟨x,e⟩ := Set.ne_empty_iff_nonempty.mp (mt LowerSet.coe_eq_empty.mp b.ne')
    refine ⟨⟨_,x.property,(marked u x).mpr e⟩,?_⟩
    by_contra h
    apply t.ne
    apply top_unique
    apply LowerSet.coe_subset_coe.mp
    intro i _
    exact (marked u i).mp (Bool.eq_true_of_not_eq_false (fun g => h ⟨_,i.property,g⟩))

end
end WeakUnits.Geometry.Subdivision.SlotCuts
