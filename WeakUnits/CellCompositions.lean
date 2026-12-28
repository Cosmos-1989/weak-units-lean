module
public import WeakUnits.TowerCompositions

@[expose] public section

/-! # Preservation of inner units by each operation, tested on cells -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

variable {A : Layer S} {h : d < w} {R : Tower w S n} {U : Tower w A.next n}

open Disks (globes)
open Labels.Arrays
variable {i : Fin w} {b c : B}

def preservesUnits (h : d < w) (U : Tower w A.next n) (p : S.P i a b c) : Prop :=
  ∀ (x : A.X a) (y : A.X b) (s : Cells.Hom U.layer x x) (t : Cells.Hom U.layer y y),
    UnitCell h U s → UnitCell h U t →
    UnitCell h U (x := A.op p x y) (U.layer.op (low p x x y y) s t)

theorem loops_iff (p : S.P i a b c) (r : U.Recursive) :
    preservesLoops h U p ↔ preservesUnits h U p := by
  constructor
  · intro g x y s t l k
    have m := g x y (name U s) (name U t) ((acts_iff h r s).mpr l) ((acts_iff h r t).mpr k)
    change Acts (atoms U.system) ⟨d,h⟩ rfl (ClassOf U.marks) (x := A.op p x y)
      ((U.system.atShape (theta n).pt).op (low p x x y y) (name U s) (name U t)) at m
    rw [named_product] at m
    exact (acts_iff h r _).mp m
  intro g x y s t
  obtain ⟨s,rfl⟩ : ∃ u : Cells.Hom U.layer x x, name U u = s := ⟨_,name_read s⟩
  obtain ⟨t,rfl⟩ : ∃ u : Cells.Hom U.layer y y, name U u = t := ⟨_,name_read t⟩
  intro l k
  have m := (acts_iff h r _).mpr (g x y s t ((acts_iff h r s).mp l) ((acts_iff h r t).mp k))
  rw [← named_product] at m
  exact m

def ClosedOp : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    Tower w S n → {i : Fin w} → {a b c : B} → S.P i a b c → Prop
  | _,_,_,_,.last _,_,_,_,_,_ => True
  | _,_,_,_,.step h A U,_,a,b,_,p =>
    preservesUnits h U p ∧
      ∀ (x x' : A.X a) (y y' : A.X b), ClosedOp U (low p x x' y y')

theorem markedOp_iff (r : R.Recursive) (p : S.P i a b c) :
    MarkedOp R p ↔ ClosedOp R p := by
  induction R with
  | last => exact ⟨fun _ => trivial,fun _ j => Fin.elim0 j⟩
  | step h A U ih =>
    rw [markedOp_step,ClosedOp]
    exact and_congr (loops_iff p r.tail) (forall_congr' fun x => forall_congr' fun x' =>
      forall_congr' fun y => forall_congr' fun y' => ih r.tail (low p x x' y y'))

def ClosedAt (h : d < w) (U : Tower w A.next n) (a : B) :=
  ∀ x y z : A.X a, ClosedOp U (high h x y z)

theorem closedAt_iff (a : B) (r : U.Recursive) : Closed h U.marks a ↔ ClosedAt h U a :=
  ⟨fun g x y z => (markedOp_iff r (high h x y z)).mp (fun j => g j),fun g j {x y z} =>
    (markedOp_iff r _).mpr (g x y z) j⟩

end
end WeakUnits.Cells.Native.Tower.Coord
