module
public import WeakUnits.SummandStrings

@[expose] public section

/-! # Joint surjectivity and fibrewise injectivity of the positive nerve maps -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (S i) n} {V : Tower w T n} {j : ∀ i, Strict (f i) (U i) V}
open Tower.Coord (head)

theorem Forms.total (c : Forms s U V j) : Total j := by
  induction c with
  | last s A =>
    intro _ b x
    change At _ A b at x
    cases x with
    | put i a x => exact ⟨i,a,x,rfl,HEq.rfl⟩
  | step h _ ih => exact total_step ih h

theorem put_inj {i : I} {a : C i} {x y : (A i).X a}
    (e : At.put (f := f) (A := A) i a x = At.put i a y) : x = y := by
  have h : (⟨i,a,x⟩ : Σ i, Σ a, (A i).X a) = ⟨i,a,y⟩ :=
    congrArg (fun z => unpack (f := f) (A := A) ⟨_,z⟩) e
  cases h
  rfl

theorem Forms.injective (c : Forms s U V j) (t : (theta n).Obj) (i : I) (a : C i) :
    Function.Injective (((j i).onNerve.atShape t).val a) := by
  induction c with
  | last s A => exact fun _ _ e => put_inj (A := A) e
  | @step d n C B S T f s A U V j h e ih =>
    intro x y k
    change String (U i).system a t at x y
    change String.map (p := put s A i) (j i).onNerve x =
      String.map (p := put s A i) (j i).onNerve y at k
    have l : x.node = y.node := funext fun b => funext fun hb =>
      put_inj (f := f) (A := A) (i := i) (a := a)
        (congrArg (fun r => r.node b hb) k)
    cases x with | mk u x =>
      cases y with | mk v y =>
        change u = v at l
        subst v
        refine String.ext (fun _ _ => rfl) ?_
        intro b
        apply heq_of_eq
        apply ih (t.slot b) _
        exact congrFun (eq_of_heq (String.mk.inj k).2) b

end
end WeakUnits.Cells.Native.Union
