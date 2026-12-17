module
public import WeakUnits.ComposingRegions

@[expose] public section

/-! # The actual bases in dimension two -/
namespace WeakUnits.Interval.Column
open Words Cutting CutMaps Pasting Theta
variable {C G : Type} {M : Model G C} {K : Book M} {A B : Category C} {a : C}

/-- Subdivision of a string by an active ordinal map. -/
def Refines (p q : Column B a) :=
  ∃ f : Arrow p.n q.n, Support.Ordinal.Active f ∧ q.path.res f = p.path

def bases (B : Category C) (a : C) : Thin where
  Obj := Column B a
  le := Refines
  refl p := ⟨_,Support.Ordinal.active_id _,rfl⟩
  trans := by
    rintro p q r ⟨f,u,l⟩ ⟨g,v,k⟩
    exact ⟨_,Support.Ordinal.active_mul u v,
      (congrArg (Chain.res f) k).trans l⟩

variable {p q r : Column B a}

namespace Refines
noncomputable def map (e : Refines p q) : Arrow p.n q.n := e.choose
theorem active (e : Refines p q) : Support.Ordinal.Active e.map := e.choose_spec.1
theorem value (e : Refines p q) : q.path.res e.map = p.path := e.choose_spec.2

theorem unique (L : Length B) (e : Refines p q) {f : Arrow p.n q.n}
    (u : Support.Ordinal.Active f) (g : q.path.res f = p.path) : f = e.map :=
  L.active_unique q.pos u e.active (g.trans e.value.symm)

theorem unit (L : Length B) (e : Refines p p) : e.map = Arrow.ident p.n :=
  (e.unique L (Support.Ordinal.active_id _) rfl).symm

theorem comp (L : Length B) (e : Refines p q) (g : Refines q r) (h : Refines p r) :
    h.map = e.map.comp g.map :=
  (h.unique L (Support.Ordinal.active_mul e.active g.active)
    ((congrArg (Chain.res e.map) g.value).trans e.value)).symm

end Refines

noncomputable def allocation (L : Length B) (a : C) : Allocation (bases B a) where
  J p := Fin (Column.n p)
  hit e := Cross (Refines.map e)
  onto e j := Support.Ordinal.onto (Refines.active e) j
  disjoint _ := same_slot
  self p i := by erw [Refines.unit L]; exact Theta.self _
  comp := by
    intro p q r e g i j k h l
    erw [Refines.comp L e g]
    exact compose_cross h l

theorem piece (V : Lower K B) (e : Refines p q) (i) :
    Nonempty (K.Regions (p.path.edge i) q.path.edge (Cross e.map i) (q.path.portion e.map i)) := by
  rw [← e.value]
  exact V.lower_res _ _ _

theorem whole (V : Lower K B) (p : Column B a) :
    Nonempty (K.Regions a p.path.edge (fun _ => True) p.path.all) := by
  generalize e : p.path = w
  have u := V.lower_all w
  rw [← e,p.total] at u
  rw [← e]
  exact u

noncomputable def assembly (L : Length B) (T : Stack A B) (H : Attached K A)
    (V : Lower K B) (a : C) : Assembly K a (allocation L a) where
  cell p := Chain.edge (Column.path p)
  combine p := Chain.all (Column.path p)
  whole p := Classical.choice (whole V p)
  part := fun {_ q} e i => Chain.portion (Column.path q) (Refines.map e) i
  piece e i := Classical.choice (piece V e i)
  coherent := by
    intro p q e i j h x
    exact Book.Regions.nested (Classical.choice (whole V p)) (Classical.choice (whole V q))
      (fun l => Classical.choice (piece V e l))
      (Chain.combine T H (Refines.active e) (Refines.value e)) i j h x

end WeakUnits.Interval.Column
