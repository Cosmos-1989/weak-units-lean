module
public import WeakUnits.SheetsOver

@[expose] public section

/-! # Recovering all three levels of a shape map -/
namespace WeakUnits.Interval.Roof
open Theta Pasting Stack
variable {X Y Z : Roof}

def level (X : Roof) (i : Place X.down) : OrdinalShape :=
  Shape.slot (X.slot i.1) i.2

abbrev Routes (f : Hom X.down Y.down) :=
  ∀ i j, Visits f i j → Arrow (X.level i).len (Y.level j).len

variable {f : Hom X.down Y.down}

def rise (u : Routes (X := X) (Y := Y) f) : Hom X Y where
  outer := f.outer
  inner i j h := {
    outer := Hom.outer (C := Theta.base) (X := X.down.slot i) (Y := Y.down.slot j) (f.inner i j h)
    inner k l v := OrdinalShape.map _ _ (u ⟨i,k⟩ ⟨j,l⟩ ⟨h,v⟩) }

def Active (u : Routes (X := X) (Y := Y) f) :=
  ∀ i j h, Support.Ordinal.Active (u i j h)

theorem outer_rise (u : Routes (X := X) (Y := Y) f) :
    project (rise u) = f := by
  refine Hom.ext rfl ?_
  intro i j h v
  exact OrdinalShape.ext rfl

theorem active_rise {u : Routes (X := X) (Y := Y) f}
    (h : (Support.thetaSystem 2).active f) (k : Active u) :
    (Support.thetaSystem 3).active (rise u) := by
  refine ⟨h.1,?_⟩
  intro i j v
  refine ⟨(h.2 _ _ v).1,?_⟩
  intro r s g
  exact (OrdinalShape.active_iff _).mpr (k ⟨i,r⟩ ⟨j,s⟩ ⟨v,g⟩)

theorem active_routes {u : Routes (X := X) (Y := Y) f}
    (h : (Support.thetaSystem 3).active (rise u)) : Active u := by
  rintro ⟨i,k⟩ ⟨j,l⟩ ⟨v,g⟩
  exact ((h.2 i j v).2 k l g).1

noncomputable def read (d : Hom X Y) : Routes (X := X) (Y := Y) (project d) :=
  fun i j h => Hom.outer (Hom.inner (d.inner i.1 j.1 h.choose) i.2 j.2 h.choose_spec)

theorem rise_read (d : Hom X Y) : rise (read d) = d := by
  refine Hom.ext rfl ?_
  intro i j h t
  refine Hom.ext rfl ?_
  intro k l v g
  exact OrdinalShape.ext rfl

theorem lift {d : Hom X Y} (h : project d = f) :
    ∃ u : Routes (X := X) (Y := Y) f, rise u = d := by
  subst f
  exact ⟨_,rise_read d⟩

end WeakUnits.Interval.Roof
