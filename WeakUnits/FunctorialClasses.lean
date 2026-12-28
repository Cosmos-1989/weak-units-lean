module
public import WeakUnits.FunctorialTower

@[expose] public section

/-! # A weak unit determines exactly one component under only the inner hypotheses -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

theorem unit_class (r : U.Recursive) (D : Binary h U a)
    {p : U.layer.X (bd x x)} (s : WeakUnit D p) (q : U.layer.X (bd x x)) :
    (WeakUnit D q ↔ UnitCell h U q) ∧ (WeakUnit D q ↔ equivalent U (bd x x) q p) := by
  have c := (diagram_iff r).mp D.toDiagram
  have test (z : Cells.Hom U.layer x x) :=
    (unit_test r c D z).trans
      (Labels.Arrays.test_weak (N := U.system) (h := h) (x := x) (U := (step h A U).marks)
        c r.products (name U z))
  have b := (test p).mp s
  have k := (test q).trans (Labels.Arrays.weak_iff h c r.products b _)
  refine ⟨k.trans (acts_iff h r q),?_⟩
  rw [← classes r]
  exact ⟨fun f => Labels.Arrays.unique h c r.products b (k.mp f),
    fun m => (test q).mpr (Labels.Arrays.change_unit h c r.products (Eq.symm m) b)⟩

theorem all_weak (r : (step h A U).Recursive) (D : Binary h U a) (x : A.X a) :
    ∃ q : Cells.Hom U.layer x x, WeakUnit D q :=
  let ⟨q,w⟩ := all_units r a x
  ⟨q,(weak_iff r D _).mpr w⟩

theorem exists_binary (r : (step h A U).Recursive) (a : B) : Binary h U a :=
  realized r.tail (r.admits.closed a)

theorem maps_to_unit (r : (step h A U).Recursive) (D : Binary h U a)
    (p : Cells.Hom U.layer x x) :
    UnitCell h U p ↔
      ∃ q : Cells.Hom U.layer x x, WeakUnit D q ∧ equivalent U (bd x x) p q := by
  constructor
  · intro g
    have l := (weak_iff r D _).mpr g
    exact ⟨p,l,(unit_class r.tail D l p).2.mp l⟩
  rintro ⟨q,l,e⟩
  exact (weak_iff r D _).mp ((unit_class r.tail D l p).2.mpr e)

end
end WeakUnits.Cells.Native.Tower.Tensor
