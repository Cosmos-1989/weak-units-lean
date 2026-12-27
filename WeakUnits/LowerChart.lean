module
public import WeakUnits.EqualEntries
public import WeakUnits.MergeFaces
public import WeakUnits.VerticalFactors

@[expose] public section

/-! # Checking a degenerate boundary on the nodes of the columns -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
open PureSite.Binary
namespace Chart
variable {G : U.Ends → Type} {x y z : Tile G}

theorem point_entry {X Z R : (theta 1).Obj} (l : (height 1).low X)
    {a b : (objects O).Ends} (s : Native.String (Band.last G) a Z)
    (t : Native.String (Band.last G) b R) (e : a = b)
    (f : (theta 1).hom X Z) (u : (theta 1).hom Z R) (g : (theta 1).hom X R)
    (k : (theta 1).mul f u = g) (p : (site 1).has f) (q : (site 1).has g)
    (h : ∀ j v, HEq (s.node j v) (t.node _ (u.outer.bound j v))) :
    HEq ((Band.vertical G).pull f p |>.val _ s) ((Band.vertical G).pull g q |>.val _ t) := by
  cases e
  cases k
  apply heq_of_eq
  exact Native.String.ext (fun j v => eq_of_heq (h _ (f.outer.bound j v)))
    (fun j => False.elim (l j))

variable {m : Nat} {Z R : Fin m → (theta 1).Obj}
    (s : Native.String (Band.vertical G) PUnit.unit ⟨m,Z⟩)
    (t : Native.String (Band.vertical G) PUnit.unit ⟨m,R⟩)
    (u : Theta.Hom ⟨m,Z⟩ ⟨m,R⟩)

def over (d : u.outer = Pasting.Arrow.ident m) :=
  (∀ j v, s.node j v = t.node j v) ∧
  ∀ i j v, HEq ((s.cell i).node j v)
    ((t.cell i).node _ ((u.inner i i (d.symm ▸ Theta.self i)).outer.bound j v))

theorem low_equal {d : u.outer = Pasting.Arrow.ident m} (h : over s t u d)
    {X : (theta 2).Obj} (f : Theta.Hom X ⟨m,Z⟩) (l : (height 2).low X)
    (p : (site 2).has f) (q : (site 2).has (Theta.mul f u)) :
    ((two G).pull f p).val PUnit.unit s = ((two G).pull (Theta.mul f u) q).val PUnit.unit t := by
  refine same_along s t h.1 (by decide) f (Theta.mul f u) p q ?_ ?_
  · change f.outer = f.outer.comp u.outer
    rw [d]
    rfl
  intro j k a b
  have y : Cross u.outer k k := d.symm ▸ Theta.self k
  exact point_entry (l j) (s.cell k) (t.cell k)
    (pairEq bd (h.1 _ _) (h.1 _ _)) _ _ _ (component f u j k k a y b).symm (p.2 j k a) (q.2 j k b) (h.2 k)

end Chart

end
end WeakUnits.Cells.Plane
