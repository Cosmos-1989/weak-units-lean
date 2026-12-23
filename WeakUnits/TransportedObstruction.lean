module
public import WeakUnits.CommonReplacement

@[expose] public section

/-! # The obstruction map into a path space in the starting globe fibre -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Outer (CompleteSegal)
open Outer.UnitPaths.Globe (boundaries HasBound full_bound cutLast first two three four_bound
  first_bound two_bound three_bound segal)
open Pasting.Fillers (Level)

open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Bar Bar.Diagram.Base
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic basepoint terminate)
open Pasting.Arc (atEnd)
namespace Step
variable (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.larger) Y).obj 0) (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

open Pasting.Fillers (between)
open Pasting.Fillers.Moving (side)
abbrev fibreAtStart := side (evaluate Y (Attachment.cut A.smaller A.topCell))
  (Interval.edge g A.topCell) 0

include k h

theorem transported_target : ∃ a b : (A.fibreAtStart g).obj 0,
    ∃ f : Map (A.target e g h) (between a b), HEquiv f := by
  rw [target_eq]
  obtain ⟨a,f,t⟩ := Pasting.Fillers.Moving.model
    (evaluate Y (Attachment.cut A.smaller A.topCell)) (Interval.edge g A.topCell)
    (Interval.ends e A.topCell) (Interval.sides e g h _) (evaluate_fib k.injective _)
  exact ⟨a,_,f,t⟩

theorem to_paths : ∃ a b : (A.fibreAtStart g).obj 0,
    ∃ m : Map (nerve (Term.presentations p)) (between a b),
      ((∃ t, (∀ j, atEnd t j = e j) ∧ (select Y (top A.smaller)).app t = g) ↔
        ∃ z, Homotopic m ((terminate _).thenMap (basepoint z))) := by
  obtain ⟨a,b,f,l,v,_⟩ := A.transported_target e g h k
  obtain ⟨s⟩ := Acyclic.point (A.choices (Interval.problem e g h) k)
  let m := A.atNerve (Interval.problem e g h) s
  refine ⟨a,b,m.thenMap f,((A.path_criterion e g h k).2 s).trans ?_⟩
  constructor
  · rintro ⟨z,r⟩
    exact ⟨f.app z,(r.post f).trans (.of_eq (Pasting.Map.ext fun _ => f.natural _ z))⟩
  rintro ⟨z,r⟩
  exact ⟨l.app z,(v.pre m).symm.trans ((r.post l).trans
    (.of_eq (Pasting.Map.ext fun _ => l.natural _ z)))⟩

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
