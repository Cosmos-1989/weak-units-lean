module
public import WeakUnits.IteratedSegalFamilies

@[expose] public section

/-! # The hom-object and row definitions of complete iterated Segal spaces coincide -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

open Multi (Fold)
open Prolong.Full (AxisComplete)
open Prolong.Full.InnerIndex (lane)
variable {T : Pre (delta (product n))}

theorem rows_of_homs (d : CategoryObject (Inner.complete 0 n) T) (m : Nat) :
    Fold n (lane T m) :=
  row_from_tuples d.toReduced m (fun z =>
    Mixed.last.mp (CategoryObject.tuple (Q := Mixed.Presentation.theory 0 n) d z))

theorem hom_objects (n : Nat) (T : Pre (delta (product n))) :
    Fold (n+1) T ↔ CategoryObject (Inner.complete 0 n) T ∧ AxisComplete T := by
  constructor
  · intro h
    have k := Mixed.last.mpr h
    exact ⟨(presented_iff (Mixed.Presentation.theory 0 n)).mpr
      ⟨h.1,fun z => Mixed.CSS.homs k z⟩,h.2.1⟩
  rintro ⟨d,t⟩
  exact ⟨d.regular,t,rows_of_homs d⟩

theorem bounded_hom_objects (n : Nat) (T : Pre (delta (product n))) :
    Mixed.Truncated 0 (n+1) T ↔
      CategoryObject (Inner.truncated 0 n) T ∧ AxisComplete T := by
  constructor
  · intro h
    exact ⟨(presented_iff (Mixed.Presentation.bounded 0 n)).mpr
      ⟨h.1.1,fun z => Mixed.Truncated.homs h z⟩,h.1.2.1⟩
  rintro ⟨d,t⟩
  have e := (presented_iff (Mixed.Presentation.bounded 0 n)).mp d
  have v := (presented_iff (Mixed.Presentation.theory 0 n)).mpr
    ⟨e.1,fun z => (e.2 z).1⟩
  exact ⟨Mixed.last.mpr ((hom_objects n T).mpr ⟨v,t⟩),fun z => (e.2 z).2⟩

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
