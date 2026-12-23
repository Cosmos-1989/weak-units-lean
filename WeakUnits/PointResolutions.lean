module
public import WeakUnits.PointTower

@[expose] public section

/-! # The free point resolutions J₁, J₂ and J₃ -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < 4} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)

open Theta.Positive.Selector
namespace PointModel
open Pasting (HEquiv)
open Pasting.Translation (IsPoint)

abbrev level (A : Layer S) := free A.next (fun _ => Unit)

def gen (A : Layer S) (b : A.Ends) : (level A).X b :=
  includeGen (G := fun _ => Unit) A.next ()

def one (A : Layer S) (h : d < 4) := lift (A := A) h (top A.next)

def two (A : Layer S) (h : d < 4) (k : d+1 < 4) :=
  lift (A := A) h (one (level A) k)

def three (A : Layer S) (h : d < 4) (k : d+1 < 4) (l : d+2 < 4) :=
  lift (A := A) h (two (level A) k l)

variable (h : d < 4) (k : d+1 < 4) (l : d+2 < 4)

abbrev J₁ := one (vertex d) h
abbrev J₂ := two (vertex d) h k
abbrev J₃ := three (vertex d) h k l

theorem one_resolved (g : ∀ b, Nonempty (A.X b)) : Resolved (one A h) :=
  step base h g

theorem two_resolved (g : ∀ b, Nonempty (A.X b)) : Resolved (two A h k) :=
  step (one_resolved k (fun b => ⟨gen A b⟩)) h g

theorem three_resolved (g : ∀ b, Nonempty (A.X b)) : Resolved (three A h k l) :=
  step (two_resolved k l (fun b => ⟨gen A b⟩)) h g

theorem point₁ : Resolved (J₁ h) := one_resolved h (fun _ => ⟨()⟩)
theorem point₂ : Resolved (J₂ h k) := two_resolved h k (fun _ => ⟨()⟩)
theorem point₃ : Resolved (J₃ h k l) := three_resolved h k l (fun _ => ⟨()⟩)

def selectObj (x : A.X a) : Step (Slice.atWall S a) (vertex d) A where
  val _ _ := x
  mult p := False.elim p

def selectGen {C : Type} {T : Signature C d} {A' : Layer T}
    {f : FaceMap S T} (p : Step f A A') {L : Layer A'.next}
    (v : ∀ b, L.X (p.next.map b)) : Step p.next (level A) L where
  val := extension (p.next.pull L) (G := fun _ => Unit) (fun b _ => v b)
  mult := (free_extension _ _).1

theorem gen_select {C : Type} {T : Signature C d} {A' : Layer T}
    {f : FaceMap S T} (p : Step f A A') {L : Layer A'.next}
    (v : ∀ b, L.X (p.next.map b)) (b : A.Ends) :
    (selectGen p (L := L) v).val b (gen A b) = v b := rfl

end PointModel

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
