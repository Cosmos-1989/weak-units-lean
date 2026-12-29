module
public import WeakUnits.NamedRestriction
public import WeakUnits.ReadAllLabels

@[expose] public section

/-! # Restriction and naturality for an entire parallel family of cells -/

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

variable {P : B → Pre (theta n)} {Q : C → Pre (theta n)}
    {X : B → Space.{0} n} {Y : C → Space.{0} n}

structure Layers (p : ∀ b, Stage (P b) (X b)) (q : ∀ c, Stage (Q c) (Y c))
    (σ : FaceMap S T) where
  top : ∀ b, Transform (P b) (Q (σ.map b))
  sets : ∀ b, Hom (X b) (Y (σ.map b))
  compares : ∀ b, Map (p b) (q (σ.map b)) (top b) (sets b)

namespace Layers
variable {p : ∀ b, Stage (P b) (X b)} {q : ∀ c, Stage (Q c) (Y c)} {σ : FaceMap S T}

def Respects (w : Layers p q σ) (v : Step σ A D) (l : Names A P) (r : Names D Q) :=
  ∀ b x, ((w.top b).val (theta n).pt).app (l b x) = r _ (v.val b x)

theorem natural (w : Layers p q σ) {v : Step σ A D} {l : Names A P} {r : Names D Q}
    (h : w.Respects v l r) (b : B) (x : A.X b) :
    (w.sets b).app (mark p l b x) = mark q r _ (v.val b x) :=
  ((w.compares b).on_cells (l b x)).trans (congrArg (cell _) (h b x))
end Layers

section
variable {P : B → Pre (theta (n+1))} {Q : C → Pre (theta (n+1))}
  {X : B → Space.{0} (n+1)} {Y : C → Space.{0} (n+1)}
  {p : ∀ b, Stage (P b) (X b)} {q : ∀ c, Stage (Q c) (Y c)} {σ : FaceMap S T}

namespace Layers
variable (w : Layers p q σ) {v : Step σ A D} {l : Names A P} {r : Names D Q}
    (h : w.Respects v l r)

def cut (b : A.Ends) :=
  restrict (w.compares b.wall) (l _ b.src) (l _ b.tgt) (h _ b.src) (h _ b.tgt)

def next : Layers (step (n := n) p l) (step (n := n) q r) v.next :=
  ⟨fun b => (w.cut h b).thetaMap,fun b => (w.cut h b).setsMap,
    fun b => (w.cut h b).compares⟩

end Layers
end

end
end WeakUnits.Tamsamani.Named
