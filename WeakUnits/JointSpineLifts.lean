module
public import WeakUnits.RelativeProbes

@[expose] public section

/-! # From joint restrictions to the endpoint and relative spine fibrations -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

open GlobeTest (ends mem agree_ends)
open Probes.Spine (Face cut part member Bars agreement item)
open Pasting.Over.Fields (Record)
variable {S : Shape C} {R : Shape C → Prop}

def pick (A : Boundary E Z) (i : Bool) : Map A.ends (Boundary.tip E) where
  app u := if i then u.right else u.left
  natural _ _ := by cases i <;> rfl

theorem Joint.endpoints (k : Joint A R) (t : R (pt C)) (h : R (susp x)) :
    KanFibration (A.endpoint x) := by
  apply k (D := fun _ : Bool => pt C) h (fun _ => t) (ends x) (mem W x) _ (pick A)
  · intro n s v e
    exact Boundary.Pair.ext (A := A) (a := s) (b := v) (e false) (e true)
  · intro n y z
    exact agree_ends x (fun j => (pick A j).app z)
  · intro n z i j
    have u (i) : (A.proj _).app ((pick A i).app z) = z.key := by
      cases i
      · exact z.atLeft
      exact z.atRight
    exact (u i).trans (u j).symm
  intro n z i
  cases i <;> rfl

def forgetOuter (A : Boundary E Z) (S : Shape C) : Map (A.spans S).space (Bars E S) where
  app z := ⟨⟨(),z.key.item,fun _ => rfl⟩,z.item,fun j => by
    apply Boundary.Pair.ext (A := Ran.ground E)
    · exact congrArg (fun w : A.Pair _ => w.left) (z.fits j)
    exact congrArg (fun w : A.Pair _ => w.right) (z.fits j)⟩
  natural _ _ := rfl

def atPiece (A : Boundary E Z) (S : Shape C) (i : Face S) :
    Map (A.spans S).space (E.obj (cut S i)) :=
  (forgetOuter A S).thenMap (item E S i)

theorem Joint.spine (k : Joint A R) (p : R (pt C)) (h : R S)
    (v : ∀ j, R (susp (S.slot j))) : KanFibration (A.spine S).map := by
  have d : ∀ i, R (cut S i) := fun i => by
    cases i with
    | inl _ => exact p
    | inr j => exact v j
  apply k h d (part S) (member W S) _ (atPiece A S)
  · intro n s t e
    have key : s.key.key = t.key.key := (s.key.fits 0).symm.trans
      ((congrArg (A.proj (pt C)).app (e (.inl 0))).trans (t.key.fits 0))
    exact Record.ext (Record.ext key (fun j => e (.inl j))) (fun j => e (.inr j))
  · intro n x z
    exact agreement E S ((forgetOuter A S).app z)
  · intro n z i j
    have same (i) : (A.proj _).app ((atPiece A S i).app z) = z.key.key := by
      cases i with
      | inl u => exact z.key.fits u
      | inr u => exact congrArg (fun w : A.Pair n => w.key) (z.fits u)
    exact (same i).trans (same j).symm
  intro n z i
  cases i <;> rfl

end Globes
end
end WeakUnits.Theta.Positive
