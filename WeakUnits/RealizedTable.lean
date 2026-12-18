module
public import WeakUnits.TableProducts

@[expose] public section

/-! # A strictly contravariant realized table with discrete objects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Tables
open Pasting (discrete)
open Row (ord)
open Unital.Ordinal (Vtx atVertex)
open Unital.Extension.Pin (unitStep pair_cases)
variable {I : Type}

open Assembly (prod productMarks fullProd productMap proj gather stable)
open Assembly.Sums (disc)
open Disks (globes)
open Realization (insert realize send Pointwise)
variable {J : Type} {P : J → Space (site n)} (A : ∀ j, Marking (globes n) (P j))
  (q : I → I → J)

namespace MarkedTable
variable {A q} (D : MarkedTable A q)

variable (A q) in
def space : (a : Nat) → Names I a → Pre (theta n)
  | 0,_ => disc (theta n) Unit
  | _+1,z => realize (flags A q z)

def pull : {a b : Nat} → (u : Face a b) → (z : Names I b) →
    Transform (space A q b z) (space A q a (sub z u))
  | 0,_,_,_ => ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | _+1,0,u,_ => False.elim (Nat.not_succ_le_zero _ (Runs.size u.property))
  | _+1,_+1,u,z => send (D.cut u z)

theorem law {a : Nat} (z : Names I a) :
    D.pull (ord.one a) z = Transform.id (space A q a z) := by
  cases a with
  | zero => exact Transform.ext fun _ _ _ => rfl
  | succ a =>
    change send (D.cut _ z) = _
    rw [D.ident]
    exact Realization.send_unit _

theorem combine (u : Face a b) (v : Face b d) (z : Names I d) :
    (D.pull v z).thenMap (D.pull u (sub z v)) = D.pull (ord.mul u v) z := by
  cases a with
  | zero => exact Transform.ext fun _ _ _ => rfl
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Runs.size u.property))
    | succ b =>
      cases d with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Runs.size v.property))
      | succ d =>
        exact (Realization.send_comp _ _).symm.trans (congrArg send (D.comp u v z))

def table : Table I (theta n) := ⟨space A q,D.pull,D.law,D.combine⟩

def constant : D.table.Constant := fun _ _ =>
  ⟨Pasting.identity _,Pasting.identity _,fun _ => rfl,fun _ => rfl⟩

theorem complete : D.table.Complete := by
  intro a z
  cases a with
  | zero => exact Assembly.Sums.discrete_complete n Unit
  | succ a => exact Realization.complete _

variable (A q) in
def place : (a : Nat) → (z : Names I a) →
    Mor (links P q z) (restrict (site n) (space A q a z))
  | 0,_ => ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
  | _+1,z => insert (flags A q z)

theorem transport (u : Face a b) (z : Names I b) :
    (place A q b z).seq (arrow (site n) (D.pull u z)) =
    (D.cut u z).map.seq (place A q a (sub z u)) := by
  cases a with
  | zero => exact Mor.ext fun _ _ _ => rfl
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Runs.size u.property))
    | succ b => exact Realization.natural (D.cut u z)

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
