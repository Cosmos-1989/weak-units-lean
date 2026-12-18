module
public import WeakUnits.RepresentativeNerve
public import WeakUnits.RepresentativePresentation

@[expose] public section

/-! # Both directions of the selected diagram comparison preserve markings -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Native Native.FourNerve

open Theta.Disks (globes)
open Realization

theorem reflects (i : (globes 4).kind)
    (t : ((FourNerve.nerve U.model).obj ((globes 4).upper i)).obj 0) :
    (FourNerve.marks U.model).has i t ↔
      U.marks.has i ((U.forward.val _).app t) := by
  have one : ∀ {x} {r s : ((FourNerve.nerve U.model).obj x).obj 0},
      (U.forward.val x).app r = (U.forward.val x).app s → r = s :=
    fun e => U.nativeLevel₀.inj (congrArg Subtype.val e)
  change Fin 4 at i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · constructor
    · rintro ⟨a,x,v,h,rfl⟩
      exact ⟨a,x,v,h,(U.forward₁ v).symm⟩
    · rintro ⟨a,x,v,h,e⟩
      exact ⟨a,x,v,h,one ((U.forward₁ v).trans e)⟩
  · constructor
    · rintro ⟨a,x,v,h,rfl⟩
      exact ⟨a,x,v,h,(U.forward₂ v).symm⟩
    · rintro ⟨a,x,v,h,e⟩
      exact ⟨a,x,v,h,one ((U.forward₂ v).trans e)⟩
  · constructor
    · rintro ⟨a,x,v,h,rfl⟩
      exact ⟨a,x,v,h,(U.forward₃ v).symm⟩
    · rintro ⟨a,x,v,h,e⟩
      exact ⟨a,x,v,h,one ((U.forward₃ v).trans e)⟩
  · constructor
    · rintro ⟨a,x,v,h,rfl⟩
      exact ⟨a,x,v,h,(U.forward₄ v).symm⟩
    · rintro ⟨a,x,v,h,e⟩
      exact ⟨a,x,v,h,one ((U.forward₄ v).trans e)⟩

def outward : Marking.Hom (FourNerve.marks U.model) U.marks :=
  ⟨U.forward,fun i t => (U.reflects i t).mp⟩

def inward : Marking.Hom U.marks (FourNerve.marks U.model) where
  map := U.backward
  keep i v h := by
    apply (U.reflects i _).mpr
    have z := congrArg (fun q : Mor U.grids.discrete U.grids.discrete => (q.val _).app v)
      U.backward_forward
    exact (congrArg (U.marks.has i) z).mpr h

def isoTo : Transform (real U.model) U.realization := send U.outward
def isoFrom : Transform U.realization (real U.model) := send U.inward

theorem iso_left : U.isoTo.thenMap U.isoFrom = Transform.id _ :=
  (send_comp _ _).symm.trans ((congrArg send (show U.outward.seq U.inward =
    Marking.Hom.unit (FourNerve.marks U.model) from Marking.Hom.ext U.forward_backward)).trans
    (send_unit _))

theorem iso_right : U.isoFrom.thenMap U.isoTo = Transform.id _ :=
  (send_comp _ _).symm.trans ((congrArg send (show U.inward.seq U.outward =
    Marking.Hom.unit U.marks from Marking.Hom.ext U.backward_forward)).trans
    (send_unit _))
end
end Representative
end WeakUnits.Rewriting.Construction
