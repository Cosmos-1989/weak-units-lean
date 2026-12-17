module
public import WeakUnits.ExteriorBase

@[expose] public section

/-! # Dimension preservation for the three-level wreath nerve -/
namespace WeakUnits.Rewriting.Strict3.Sheet
open Theta Interval Stack Collapse
variable {E : Type} {M : Strict3 E} {X : Roof} {p : M.Sheet X}

def Positive (p : M.Sheet X) :=
  p.down.base.Positive ∧ (∀ i, (p.side i).base.Positive) ∧
    ∀ i j, ((p.side i).string j).Positive

theorem proper_down (D : Directed M.direct) (k : ∀ i j, ((p.side i).string j).Positive)
    (h : p.Proper) : p.down.Proper := by
  intro i e
  exact h i (Inside.reflects_unit D (p := p.side i) (k i) e)

theorem proper_up (h : p.down.Proper) : p.Proper := by
  intro i e
  apply h i
  have t : p.side i = Inside.nil M (X.slot i) := e
  exact (congrArg Label.base t).trans (Inside.base_nil M _)

theorem reduced (D : Directed M.direct) (L : Directed M.high.vertical) :
    Nondegenerate (Support.thetaSystem 3) M.nerve (x := X) p ↔ p.Positive := by
  refine (Enriched.Panel.nondegenerate_iff (thetaClosed 2) (p := p)).trans ?_
  have k : (∀ i, Nondegenerate (Support.thetaSystem 2) M.outside.hom (p.col i)) ↔
      (∀ i, (p.side i).base.Positive) ∧ ∀ i j, ((p.side i).string j).Positive := by
    rw [← forall_and]
    exact forall_congr' fun i => Label.reduced D (p := p.side i)
  rw [k]
  exact ⟨fun h => ⟨Label.active_base L (proper_down D h.2.2 h.1) h.2.1,h.2⟩,
    fun h => ⟨proper_up (Label.proper_of_base h.1),h.2⟩⟩

end WeakUnits.Rewriting.Strict3.Sheet
