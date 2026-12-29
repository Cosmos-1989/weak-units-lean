module
public import WeakUnits.FamiliesOverConstant
public import WeakUnits.StringFibrancy

@[expose] public section

/-! # Fibration of the space of composable arrows over its first object -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

open Pasting (StringDiagram PartialMap val_eq)
open Pasting.StringDiagram (Entry)
theorem first_kan {P : StringDiagram n} (q : ∀ i, KanFibration (P.src i)) :
    KanFibration (P.vertex 0) := by
  intro K U V u k z a d
  let s (j) := z.post (P.vertex j)
  let D (j) := {v : PartialMap V P.points // v.restr u = s j}
  let A (i : Fin n) (x : D i.castSucc) (y : D i.succ) := ∃ w : PartialMap V (P.edge i),
    w.restr u = z.post (P.column i) ∧ w.post (P.src i) = x.val ∧ w.post (P.dst i) = y.val
  have inc (i) (x : D (Fin.castSucc i)) : ∃ y, A i x y := by
    obtain ⟨w,l,v⟩ := q i u k (z.post (P.column i)) x.val
      ((PartialMap.ext fun t h => (z.val t h).left i).trans x.property.symm)
    exact ⟨⟨w.post (P.dst i),PartialMap.ext fun t h =>
      (congrArg (P.dst i).app (val_eq l t h)).trans ((z.val t h).right i)⟩,w,l,v,rfl⟩
  let g : ∀ i, D i := Fin.induction ⟨a,d.symm⟩ (fun i b => (inc i b).choose)
  have o (i : Fin n) : A i (g i.castSucc) (g i.succ) := by
    unfold g
    rw [Fin.induction_succ]
    exact (inc _ _).choose_spec
  let w := fun i => (o i).choose
  have e := fun i => (o i).choose_spec
  exact ⟨⟨fun x l => ⟨fun i => (g i).val.val x l,fun i => (w i).val x l,
      fun i => val_eq (e i).2.1 x l,fun i => val_eq (e i).2.2 x l⟩,
    fun v x l => Entry.ext (fun i => (g i).val.natural v x l) (fun i => (w i).natural v x l)⟩,
    PartialMap.ext fun x l => Entry.ext (fun i => val_eq (g i).property x l)
      (fun i => val_eq (e i).1 x l),rfl⟩

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
