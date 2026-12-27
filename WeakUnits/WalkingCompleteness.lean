module
public import WeakUnits.WalkingExtension

@[expose] public section

/-! # Walking-isomorphism evaluation at the initial object and the marked edge -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

def atStart : Hom (row 0) origin.obj where
  app _ := ⟨fun _ => 0,fun _ => rfl⟩
  nat _ _ _ := rfl

def project (A : Space.{0} 1) : Hom A (row 0) where
  app _ := Delta.drop _
  nat _ _ _ := rfl

theorem toStart : (project origin.obj).comp atStart = Hom.id _ :=
  Hom.ext fun x => Subtype.ext (funext fun i => (x.property i).symm)

theorem back : atStart.comp (project origin.obj) = Hom.id _ :=
  Hom.ext fun x => (Delta.to_zero x).symm

abbrev evStart (Z : Space.{1} 1) := (arrow Z).comp (act Z (Delta.point 0))

theorem initial_inv (d : CSS.Complete Z) : Invertible (evStart Z) := by
  have k : Invertible (restrict atStart Z) := by
    have l : (restrict atStart Z).comp (restrict (project origin.obj) Z) = Hom.id _ :=
      congrArg (fun i => restrict i Z) toStart
    have r : (restrict (project origin.obj) Z).comp (restrict atStart Z) = Hom.id _ :=
      congrArg (fun i => restrict i Z) back
    exact ⟨restrict (project origin.obj) Z,l.symm ▸ Homotopic.refl _,r.symm ▸ Homotopic.refl _⟩
  have h := ((((CSS.tests Z).mp d).2.2).invertible.comp k).comp (eval_inv 0 Z)
  have t : evStart Z = ((restrict (incl origin) Z).comp
      (restrict atStart Z)).comp (evaluateRow Z 0) :=
    congrArg (Hom.comp (restrict walk Z)) (eval_act Z (Delta.point 0)).symm
  rw [t]
  exact h

def atZero : Hom walking walking := (project walking).comp (atStart.comp (incl origin))

theorem constant_path (d : CSS.Complete Z) :
    Homotopic (Hom.id _) (restrict atZero Z) := by
  apply (((CSS.tests Z).mp d).2.2).invertible.reflect
  have e : (incl origin).comp atZero = incl origin :=
    congrArg (fun i => Hom.comp i (incl origin)) toStart
  have r : (restrict atZero Z).comp (restrict (incl origin) Z) = restrict (incl origin) Z :=
    congrArg (fun i => restrict i Z) e
  rw [r]
  exact .refl _

theorem arrow_lands (d : CSS.Complete Z) : Lands (units Z) (arrow Z) := by
  have h := (constant_path d).post (arrow Z)
  apply (Closed.iff (units_closed Z) h).mpr
  have e : (restrict atZero Z).comp (arrow Z) =
      (evStart Z).comp (act Z (Delta.drop 1)) :=
    congrArg (Hom.comp (restrict (atStart.comp (incl origin)) Z))
      (eval_act Z (Delta.drop 1)) |>.trans
        (congrArg (fun t => Hom.comp t (act Z (Delta.drop 1)))
          (congrArg (Hom.comp (restrict walk Z)) (eval_act Z (Delta.point 0))))
  rw [e]
  exact fun {_ _} x => degenerate Z ((evStart Z).app x)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
