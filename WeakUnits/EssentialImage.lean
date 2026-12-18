module
public import WeakUnits.FullComplete
public import WeakUnits.RealizationAdjunction

@[expose] public section

/-! # Every object of a completed marked realization comes from the positive source -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace ObjectPart
open Pasting (Sub)
open Pasting.ComponentsOf (Closed detect)
noncomputable section
variable (U : Sub (X.obj C.pt))

open Outer
open Disks (globes)
open Pasting.ComponentsOf (saturated image_zero)
open Realization (insert realize marked unique adjoints at_shape)
variable {P : Space (site (n+1))}
    (A : Marking (globes (n+1)) P) {T : Pre (theta (n+1))}

abbrev points (n : Nat) := (theta (n+1)).pt

theorem vertex_mem {x} (f : (theta (n+1)).hom (points n) x) : (site (n+1)).has f := by
  apply inert_mem
  rw [point_repr (C := theta n) f]
  exact vertex_inert (Support.thetaSystem n) _ _

variable (u : Mor P (restrict (site (n+1)) T))

def range := (u.val (points n)).saturation

def lift : Mor P (restrict (site (n+1)) (obj (range u))) where
  val x :=
    { app := fun v => ⟨_,fun g => (congrArg (range u).has
        (u.natural g (vertex_mem g) v)).mp ((u.val (points n)).sat _)⟩
      natural := fun f v => Subtype.ext ((u.val x).natural f v) }
  natural g h t := Subtype.ext (u.natural g h t)

theorem lift_marked (k : CompleteSegal T) (h : (A.valid T).has u.plain) :
    (A.valid (obj (range u))).has (lift u).plain := by
  intro i v e
  have z := transfer (incl (range u)) (full _ (saturated _)) k.family
    (Boundary.closed (site (n+1)) _)
  exact (z.2 i _).mpr (h i v e)

theorem fills (v : ((realize A).obj (points n)).obj m) :
    (range (insert A)).has v := by
  let k := Realization.complete A
  obtain ⟨p,e⟩ := (adjoints A (complete _ (saturated _) k) (lift (insert A))).mpr
    (lift_marked _ _ k (marked A))
  let j := incl (range (insert A))
  have b : (insert A).seq (arrow (site (n+1)) (p.thenMap j)) =
      (insert A).seq (arrow (site (n+1)) (Transform.id _)) :=
    congrArg (fun g => Mor.seq g (arrow (site (n+1)) j)) e
  obtain ⟨t,l,r,_⟩ := unique A k b
  have d : ((realize A).maps (realize A)).cls (p.thenMap j).plain =
      ((realize A).maps (realize A)).cls (Transform.id _).plain :=
    Quotient.sound (Components.Path.step ⟨t,l,r⟩)
  exact saturated _ ((at_shape (a := p.thenMap j) (b := Transform.id _) d (points n)).same v)
    (at_point _ ((p.val _).app v))

theorem essential (v : ((realize A).obj (points n)).obj 0) :
    ∃ x : (P.obj (points n)).obj 0, ((realize A).obj (points n)).cls
      (((insert A).val (points n)).app x) = ((realize A).obj (points n)).cls v :=
  image_zero.mp (fills A v)

end
end ObjectPart

end Positive
end WeakUnits.Theta
