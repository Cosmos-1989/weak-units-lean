module
public import WeakUnits.TableBands

@[expose] public section

/-! # Decomposition of strings into fixed endpoint bands -/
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

open Rows (band)
open Pasting.StringDiagram (Entry)
variable {R : Space (lattice C)} (B : Objects R (discrete I))

def Path (t : C.Obj) (z : Names I a) :=
  Pasting.Families.pi (fun j : Fin a => (band B t (z j.castSucc) (z j.succ)).toSimp)

def collect (t : C.Obj) (z : Names I a) : Map (Path B t z) (graph R a t).strings where
  app := fun x =>
    { vertex i := (B.iso t).inv.app (z i)
      column j := (x j).val
      left j := (B.iso t).one _ ((x j).property.1.trans ((B.iso t).right _).symm)
      right j := (B.iso t).one _ ((x j).property.2.trans ((B.iso t).right _).symm) }
  natural u _ := Entry.ext (fun i => (B.iso t).inv.natural u (z i)) (fun _ => rfl)

def collectAll (a : Nat) (t : C.Obj) :
    SimpIso (Pasting.Families.sum (fun z : Names I a => Path B t z)) (graph R a t).strings :=
  Table.inverse
    ⟨fun z => (collect B t z.1).app z.2,fun u z => (collect B t z.1).natural u z.2⟩
    (by
      rintro n ⟨z,x⟩ ⟨w,y⟩ e
      have q : z = w := funext fun i => (B.iso t).symm.one n
        (congrArg (fun b : Entry (graph R a t) n => b.vertex i) e)
      subst w
      exact congrArg (Sigma.mk z) (funext fun j => Subtype.ext
        (congrArg (fun b : Entry (graph R a t) n => b.column j) e)))
    (by
      intro n b
      let z : Names I a := fun i => (B.iso t).to.app (b.vertex i)
      refine ⟨⟨z,fun j => ⟨b.column j,congrArg (B.iso t).to.app (b.left j),
        congrArg (B.iso t).to.app (b.right j)⟩⟩,?_⟩
      exact Entry.ext (fun i => (B.iso t).left (b.vertex i)) (fun _ => rfl))

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
