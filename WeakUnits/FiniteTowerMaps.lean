module
public import WeakUnits.FiniteTower

@[expose] public section

/-! # Levelwise strict maps and the positive nerve functor -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T}

namespace Tower

inductive Strict : {B C : Type} → {d n : Nat} →
    {S : Signature B d w} → {T : Signature C d w} → FaceMap S T →
      Tower w S n → Tower w T n → Type 1 where
  | last {B C : Type} {d : Nat} {S : Signature B d w} {T : Signature C d w}
      {f : FaceMap S T} {A : Layer S} {A' : Layer T} (p : Step f A A') :
      Strict f (.last A) (.last A')
  | step {B C : Type} {d n : Nat} {S : Signature B d w} {T : Signature C d w}
      {f : FaceMap S T} {h : d < w} {A : Layer S} {A' : Layer T}
      {U : Tower w A.next n} {V : Tower w A'.next n}
      (p : Step f A A') (q : Strict p.next U V) :
      Strict f (.step h A U) (.step h A' V)

namespace Strict
variable {U : Tower w S n} {V : Tower w T n} {L : Tower w R n} {g : FaceMap T R}

def ident (Q : Tower w S n) : Strict (FaceMap.ident S) Q Q := by
  clear U V L g f R T D C
  induction Q with
  | last A => exact .last (Step.ident A)
  | step h A U ih => exact .step (Step.ident A) ih

def seq (p : Strict f U V) (q : Strict g V L) : Strict (f.seq g) U L := by
  induction p generalizing D with
  | last a =>
    cases q with
    | last b => exact .last (a.seq b)
  | step a _ ih =>
    cases q with
    | step b t => exact .step (a.seq b) (ih t)

def onNerve (p : Strict f U V) : Map f U.system V.system := by
  clear L g R D
  induction p with
  | last a => exact constMap a _
  | @step B C d n S T f h A A' U V p q ih => exact String.extendMap (p := p) ih h

end Strict
end Tower

end Native
end
end WeakUnits.Cells
