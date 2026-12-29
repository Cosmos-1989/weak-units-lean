module
public import WeakUnits.NamedCells
public import WeakUnits.DirectGlobeLabels

@[expose] public section

/-! # Tamsamani labels over the actual parallel faces of a strict source -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section

open Theta.Positive.Outer.Action (hom)
open Recursive.Essential (pair)
open Cells
open Theta.Direct (GlobeLabels Names Reads rooms)
variable {B C : Type} {d n : Nat} {S : Signature B d} {T : Signature C d}
    {A : Layer S} {D : Layer T}

abbrev Labels (A : Layer S) (X : B → Space.{0} n) :=
  ∀ b, A.X b → Obj (X b)

def Recognizes {X : B → Space.{0} n} (R : Parallel A) (t : Labels A X) :=
  ∀ b, StrictMap.OnFibre (t b) (R b) (Eqv (X b))

def targets {X : B → Space.{0} (n+1)} (t : Labels A X) (b : A.Ends) : Space.{0} n :=
  fibre (X b.wall) (pair _ (t _ b.src) (t _ b.tgt))

structure Labelling (U : Four.{0}) (X : Space.{0} 4) where
  t₀ : Labels (objects U.O) (fun _ => X)
  t₁ : Labels U.one (targets t₀)
  t₂ : Labels U.two (targets t₁)
  t₃ : Labels U.three (targets t₂)
  t₄ : Labels U.four (targets t₃)
  h₀ : Recognizes (A := objects U.O) (X := fun _ => X) (fun _ => StrictMap.rel0 U) t₀
  h₁ : Recognizes U.rel1 t₁
  h₂ : Recognizes U.rel2 t₂
  h₃ : Recognizes U.rel3 t₃
  h₄ : ∀ b, Function.Injective (t₄ b) ∧ Function.Surjective (t₄ b)

variable {P : B → Pre (theta n)} {X : B → Space.{0} n}

def mark (p : ∀ b, Stage (P b) (X b)) (l : Names A P) : Labels A X :=
  fun b x => cell (p b) (l b x)

theorem recognizes (p : ∀ b, Stage (P b) (X b)) {l : Names A P} {R : Parallel A}
    (w : Reads R l) : Recognizes R (mark p l) :=
  fun b => identifies (p b) _ (w b)

def step {P : B → Pre (theta (n+1))} {X : B → Space.{0} (n+1)}
    (p : ∀ b, Stage (P b) (X b)) (l : Names A P) (b : A.Ends) :
    Stage (rooms (n := n) l b) (targets (mark p l) b) :=
  down (p b.wall) (l _ b.src) (l _ b.tgt)

end
end WeakUnits.Tamsamani.Named
