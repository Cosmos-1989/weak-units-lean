module
public import WeakUnits.CoherentMarking

@[expose] public section

/-! # The two marked mapping equivalences of Proposition 7.4 in the simplicial presentation -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting (HEquiv)
open Positive
namespace Disks
open Rect
variable {P : Space (site n)} (A : Marking (globes n) P) (T : Pre (theta n))

noncomputable def rectDerived := (rectMarks A).coherent (T.pull (rho n).toFun)

theorem detected (p : (P.maps (restrict (site n) T)).obj m) :
    (rectDerived A T).has ((Ran.coherent (rho n) _ _).app p) ↔ (A.valid T).has p := by
  rw [Ran.factors]
  exact ((rectMarks A).strict_iff (T.pull (rho n).toFun)
    ((restrictRect P T).app p)).trans (detect A p)

noncomputable def comparison : Map (A.valid T).toSimp (rectDerived A T).toSimp :=
  Pasting.ComponentsOf.cut (Ran.coherent (rho n) P (restrict (site n) T))
    (fun u => (detected A T _).mpr u)

theorem marked_rect (h : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv (comparison A T) :=
  Pasting.ComponentsOf.equiv (Ran.rect_equiv n P h) (fun e => A.components e)
    ((rectMarks A).coherent_closed (T.pull (rho n).toFun)) (fun p => detected A T p)

theorem marked_chain (h : SegalFibrant (Support.thetaSystem n) T) (c : Complete T) :
    HEquiv (A.select (Forms.thetaForms n) T) ∧ HEquiv (comparison A T) ∧
      HEquiv ((A.select (Forms.thetaForms n) T).thenMap (comparison A T)) := by
  have a := Pasting.HEquiv.of_trivial (marked_mapping P A h c).1
  have b := marked_rect A T h
  exact ⟨a,b,a.comp b⟩

end Disks
end WeakUnits.Theta
