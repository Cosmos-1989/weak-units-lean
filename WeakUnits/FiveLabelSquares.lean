module
public import WeakUnits.NamedNaturality
public import WeakUnits.GlobeAction

@[expose] public section

/-! # The five strict naturality squares in the Tamsamani target -/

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

open Theta.Collapse.Wreath (susp)
variable {U V : Four.{0}} {P Q : Pre (theta 4)} {X Y : Space.{0} 4}

def SetAction (l : Labelling U X) (r : Labelling V Y)
    (u : StrictMap U V) (g : Hom X Y) :=
  (∀ x : U.O, g.app (l.t₀ .unit x) = r.t₀ .unit (u.obj x)) ∧
  (∀ b x, g.app (l.t₁ b x).val = (r.t₁ _ (u.one.val b x)).val) ∧
  (∀ b x, g.app (l.t₂ b x).val.val = (r.t₂ _ (u.two.val b x)).val.val) ∧
  (∀ b x, g.app (l.t₃ b x).val.val.val = (r.t₃ _ (u.three.val b x)).val.val.val) ∧
  ∀ b x, g.app (l.t₄ b x).val.val.val.val = (r.t₄ _ (u.four.val b x)).val.val.val.val

def start {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}
    (s : Map p q f g) :
    Layers (fun _ : PUnit => p) (fun _ : PUnit => q) (FaceMap.ident initial) :=
  ⟨fun _ => f,fun _ => g,fun _ => s⟩

end
end WeakUnits.Tamsamani.Named
