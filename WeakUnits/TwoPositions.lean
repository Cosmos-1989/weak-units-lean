module
public import WeakUnits.PlaneGrothendieck

@[expose] public section

/-! # Allocation of the actual two-positions of a Θ₂ base -/
namespace WeakUnits.Interval.Stack
open Theta Pasting CutMaps Cutting
variable {X Y Z : Board}

/-- A row in an outer column. -/
abbrev Place (X : Board) := Σ i : Fin X.len, Fin (Shape.len (X.slot i))

def Visits (f : Hom X Y) (i : Place X) (j : Place Y) :=
  ∃ u : Cross f.outer i.1 j.1, Cross (Hom.outer (f.inner i.1 j.1 u)) i.2 j.2

namespace Visits
variable {f : Hom X Y} {g : Hom Y Z} {i i' : Place X} {j : Place Y} {k : Place Z}

theorem self (i : Place X) : Visits (Theta.unit X) i i :=
  ⟨Theta.self _,Theta.self _⟩

theorem unique (h : Visits f i j) (t : Visits f i' j) : i = i' := by
  rcases i with ⟨a,x⟩
  rcases i' with ⟨b,y⟩
  obtain ⟨u,g⟩ := h
  obtain ⟨v,l⟩ := t
  obtain rfl : a = b := same_slot u v
  exact congrArg (Sigma.mk _) (same_slot g l)

theorem comp (h : Visits f i j) (t : Visits g j k) : Visits (Theta.mul f g) i k := by
  obtain ⟨u,l⟩ := h
  obtain ⟨v,r⟩ := t
  refine ⟨compose_cross u v,?_⟩
  erw [component f g _ _ _ u v]
  exact compose_cross l r

theorem onto (h : (Support.thetaSystem 2).active f) (j : Place Y) :
    ∃ i, Visits f i j := by
  obtain ⟨a,u⟩ := Support.Ordinal.onto h.1 j.1
  obtain ⟨x,v⟩ := Support.Ordinal.onto (h.2 _ _ u).1 j.2
  exact ⟨⟨a,x⟩,u,v⟩

end Visits

namespace Over
variable {C : Type} {A B : Category C} {T : Stack A B} {a : C} {p q r : Over T a}

namespace Refines
noncomputable def map (e : Refines p q) : Hom p.shape q.shape := e.choose
theorem active (e : Refines p q) : (Support.thetaSystem 2).active e.map := e.choose_spec.1
theorem value (e : Refines p q) : q.label.pull e.map = p.label := e.choose_spec.2

theorem unique (G : Grid A B) (e : Refines p q) {f : Hom p.shape q.shape}
    (u : (Support.thetaSystem 2).active f) (g : q.label.pull f = p.label) : f = e.map :=
  Over.unique G u e.active g e.value

theorem unit (G : Grid A B) (e : Refines p p) : e.map = Theta.unit p.shape :=
  (e.unique G ((Support.thetaSystem 2).active_id _) p.label.ident).symm

theorem comp (G : Grid A B) (e : Refines p q) (g : Refines q r) (k : Refines p r) :
    k.map = Theta.mul e.map g.map :=
  (k.unique G ((Support.thetaSystem 2).active_mul e.active g.active)
    ((Enriched.Panel.comp _ _ _).symm.trans ((congrArg (Label.pull e.map) g.value).trans e.value))).symm

end Refines

noncomputable def allocation (G : Grid A B) (T : Stack A B) (a : C) : Allocation (all T a) where
  J p := Place (shape p)
  hit e := Visits (Refines.map e)
  onto e j := Visits.onto (Refines.active e) j
  disjoint _ := Visits.unique
  self p i := by erw [Refines.unit G]; exact Visits.self _
  comp := by
    intro p q r e g i j k h t
    erw [Refines.comp G e g]
    exact Visits.comp h t

end Over
end WeakUnits.Interval.Stack
