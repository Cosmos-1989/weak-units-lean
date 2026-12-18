module
public import WeakUnits.BandStrings

@[expose] public section

/-! # Fibrewise Segal equivalences imply the full rectangular Segal condition -/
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

namespace Table
variable (T : Table I C)

variable (p : T.Constant)

open Pasting.StringDiagram (Entry)
open Pasting.Families (pi sum add kan add_equiv)
def Cuts (z : Names I a) (t : C.Obj) := pi (fun j : Fin a => T.Piece t (sub z (unitStep j)))

def spine (z : Names I a) (t : C.Obj) : Map (T.Piece t z) (T.Cuts z t) where
  app x j := ((T.pull (unitStep j) z).val t).app x
  natural u x := funext fun j => ((T.pull (unitStep j) z).val t).natural u x

def group (z : Names I a) (t : C.Obj) : SimpIso (T.Cuts z t) (Path (T.objects p) t z) where
  to := Pasting.Families.map (fun j : Fin a => (T.bandAt p (sub z (unitStep j)) t).to)
  inv := Pasting.Families.map (fun j : Fin a => (T.bandAt p (sub z (unitStep j)) t).inv)
  left x := funext fun j => (T.bandAt p _ t).left (x j)
  right x := funext fun j => (T.bandAt p (sub z (unitStep j)) t).right (x j)

def gathered (a : Nat) (t : C.Obj) :
    SimpIso (sum (fun z : Names I a => T.Cuts z t)) (graph T.rows a t).strings :=
  SimpIso.seq
    ⟨add (fun z => (T.group p z t).to),add (fun z => (T.group p z t).inv),
      fun x => congrArg (Sigma.mk x.1) ((T.group p x.1 t).left _),
      fun x => congrArg (Sigma.mk x.1) ((T.group p x.1 t).right _)⟩ (collectAll (T.objects p) a t)

theorem gather_spine (a : Nat) (t : C.Obj) :
    (add (fun z : Names I a => T.spine z t)).thenMap (T.gathered p a t).to =
      read T.rows a t := by
  refine Map.ext fun {n} z => Entry.ext (fun i => ?_) (fun j => ?_)
  · exact ((T.objects p).iso t).symm.right ((vread T.rows t i).app z)
  exact (T.action (t := t) (unitStep j) z.1 z.2).symm

def Regular := ∀ a (z : Names I a) t, KanObject (T.Piece t z)
def SegalAt := ∀ a (z : Names I a) t, HEquiv (T.spine z t)

include p in
theorem segal (k : T.Regular) (h : T.SegalAt) : Segal T.rows := by
  intro a t
  rw [← T.gather_spine p]
  exact (add_equiv (fun z => h a z t) (fun z => k a z t)
    (fun z => kan (fun j => k 1 (sub z (unitStep j)) t))).comp (.of_iso (T.gathered p a t))

end Table

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
