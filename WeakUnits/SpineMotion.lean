module
public import WeakUnits.SpineFamilies

@[expose] public section

/-! # Simultaneous straightening on a marked spine by propagation along its slots -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

variable {T X : Pre (wreath C)}

open Pasting.Track (slab plug stationary)
open Outer (ob arr one dom cod)

namespace Row
variable {p : Hom A D} {u : Row T A K}

def Starts (u : Row T A K) (i : Vtx A.len) :=
  { w : Map (slab K) (ob T) // (plug K 0).thenMap w = u.point i }

def Shifts (u : Row T A K) (p : Hom A D) :=
  ∀ i, Lost p.outer i → A.slot i = C.pt ∧ Marked T (A.slot i) (u.arrow i)

def step (k : Adequate T) (m : u.Shifts p) (i : Fin A.len) (v : u.Starts i.castSucc) :=
  shift k (A.slot i) (u.arrow i) v.val (v.property.trans (u.left i).symm)
    (Lost p.outer i) (m i)

def nextVertex (k : Adequate T) (m : u.Shifts p) (i : Fin A.len) (v : u.Starts i.castSucc) :
    u.Starts i.succ :=
  ⟨alongR (T := T) (x := A.slot i) (step k m i v).path,
    (congrArg (fun q => q.thenMap (T.act (Strings.target (A.slot i))))
      (step k m i v).first).trans (u.right i)⟩

def moving (k : Adequate T) (m : u.Shifts p) :
    (j : Nat) → (h : j ≤ A.len) → u.Starts ⟨j,Nat.lt_succ_of_le h⟩
  | 0, _ => ⟨stationary (u.point 0),rfl⟩
  | j+1, h => nextVertex k m ⟨j,h⟩ (moving k m j (Nat.le_of_lt h))

def motion (k : Adequate T) (m : u.Shifts p) : Row T A (slab K) where
  point i := (moving k m i.val (Nat.le_of_lt_succ i.isLt)).val
  arrow i := (step k m i (moving k m i.val (Nat.le_of_lt i.isLt))).path
  left i := (step k m i (moving k m i.val (Nat.le_of_lt i.isLt))).source
  right _ := rfl

theorem initially (k : Adequate T) (m : u.Shifts p) : (motion k m).reindex (plug K 0) = u :=
  ext (fun i => (moving k m i.val (Nat.le_of_lt_succ i.isLt)).property)
    (fun i => (step k m i (moving k m i.val (Nat.le_of_lt i.isLt))).first)

def Straightened (u : Row T A K) (p : Hom A D) :=
  ∀ i, Lost p.outer i → Idle T (A.slot i) (u.arrow i)

theorem finally_idle (k : Adequate T) (m : u.Shifts p) :
    ((motion k m).reindex (plug K 1)).Straightened p :=
  fun i => (step k m i (moving k m i.val (Nat.le_of_lt i.isLt))).last

end Row

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
