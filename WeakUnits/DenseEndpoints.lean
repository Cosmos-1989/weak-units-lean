module
public import WeakUnits.DenseLabels
public import WeakUnits.LiftEdge
public import WeakUnits.RimComponents

@[expose] public section

/-! # Moving a suspended cell to any dense collection of endpoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Disk
open Action (hom atPair pairFor pair_iff)
open Pasting (Truncated SimpIso)
variable {I : Type} {α : I → (ob X).obj 0} {S : Support C} {a b : (ob X).obj 0}

abbrev base (X : Pre (wreath C)) := closed (Wide.all C).step X

def row (b : (ob X).obj 0) : Map (ob X) (base X).ends where
  app t := ⟨(),t,(ob X).constant b _,rfl,rfl⟩
  natural u _ := by apply Boundary.Pair.ext; exact rfl; exact ((ob X).constant_natural b u).symm

def col (a : (ob X).obj 0) : Map (ob X) (base X).ends where
  app t := ⟨(),(ob X).constant a _,t,rfl,rfl⟩
  natural u _ := by apply Boundary.Pair.ext; exact ((ob X).constant_natural a u).symm; exact rfl

theorem dense_pair (d : DK.Dense α) (m : (base X).Pair 0) :
    ∃ i j, (base X).ends.cls m =
      (base X).ends.cls (pairFor (a := α i) (b := α j) (base X) rfl) := by
  obtain ⟨i,e⟩ := d m.left
  obtain ⟨j,g⟩ := d m.right
  refine ⟨i,j,?_⟩
  refine (congrArg (base X).ends.cls (show m = (row (X := X) m.right).app m.left from
    by apply Boundary.Pair.ext; exact rfl; exact ((ob X).constant_zero _).symm)).trans ?_
  refine (congrArg (row (X := X) m.right).components e.symm).trans ?_
  refine (congrArg (base X).ends.cls (show (row (X := X) m.right).app (α i) =
    (col (X := X) (α i)).app m.right from
    by apply Boundary.Pair.ext; exact ((ob X).constant_zero _).symm; exact (ob X).constant_zero _)).trans ?_
  exact (congrArg (col (X := X) (α i)).components g.symm).trans
    (congrArg (base X).ends.cls (by apply Boundary.Pair.ext; exact (ob X).constant_zero _; exact rfl))

theorem moved (k : SegalFibrant S.wreathSystem X) (d : DK.Dense α)
    (t : (X.obj (susp x)).obj 0) :
    ∃ (i j : I) (u : ((hom X (α i) (α j)).obj x).obj 0),
      (X.obj (susp x)).cls u.val = (X.obj (susp x)).cls t := by
  obtain ⟨i,j,e⟩ := dense_pair d (((base X).endpoint x).app t)
  let target := pairFor (a := α i) (b := α j) (base X) rfl
  let q : Map (base X).ends (Pasting.discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have z : Rel q (((base X).endpoint x).app t) target := by
    have h : Components.Path (base X).ends.edges (((base X).endpoint x).app t) target :=
      Quotient.exact e
    apply h.map id
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u,rfl,rfl,(),rfl⟩
  obtain ⟨v,w,l⟩ := Pasting.Arc.lift_rel ((Boundary.good k _).endpoints x) z t rfl
  exact ⟨i,j,⟨v,(pair_iff (a := α i) (b := α j) (A := base X) rfl v).mp
    (l.trans ((base X).ends.constant_zero target).symm)⟩, w.components.symm⟩

end Disk
end
end Outer

end Positive
end WeakUnits.Theta
