module
public import WeakUnits.ExtractedDK

@[expose] public section

/-! # The relative comparison from strict towers to recursively enriched categories -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open ModelFor.RowProduct (width)
open ModelFor.Horizontal (root)
open ModelFor.Enriched (readHom)
open ModelFor.Endpoints (presentation)
open Shift.Homs (on_pairs H)
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
    {L : Layer (initial (n+1))} {Z : Tower (n+1) L.next n}
    (u : (Tower.step h L Z).Recursive)
    {x y z : A.X PUnit.unit} {l m : B.X PUnit.unit} {t : (theta n).Obj}
def enriched : Model (n+1) → Category n
  | ⟨.step _ _ _,r⟩ => category r

variable {X Y Z : Model (n+1)}
def onMap : {X Y : Model (n+1)} → Arrow X Y → Functor (enriched X) (enriched Y)
  | ⟨.step _ _ _,r⟩,⟨.step _ _ _,s⟩,p => extract r s p

def revertMap : {X Y : Model (n+1)} → Functor (enriched X) (enriched Y) → Arrow X Y
  | ⟨.step _ _ _,r⟩,⟨.step _ _ _,s⟩,F => assembleMap r s F

theorem on_revert (F : Functor (enriched X) (enriched Y)) : onMap (revertMap F) = F := by
  obtain ⟨X,r⟩ := X
  obtain ⟨Y,s⟩ := Y
  cases X; cases Y
  exact extract_assemble r s F

theorem revert_on (p : Arrow X Y) : revertMap (onMap p) = p := by
  obtain ⟨X,r⟩ := X
  obtain ⟨Y,s⟩ := Y
  cases X; cases Y
  exact assemble_extract r s p

theorem dk (p : Arrow X Y) : p.read.DK ↔ (onMap p).DK := by
  obtain ⟨X,r⟩ := X
  obtain ⟨Y,s⟩ := Y
  cases X; cases Y
  exact criterion r s p

theorem identity (X : Model (n+1)) : onMap (Globular.Arrow.id X) = Functor.id (enriched X) := by
  obtain ⟨X,r⟩ := X
  cases X
  exact extract_id r

theorem composition (p : Arrow X Y) (q : Arrow Y Z) :
    onMap (p.seq q) = (onMap p).seq (onMap q) := by
  obtain ⟨X,r⟩ := X
  obtain ⟨Y,s⟩ := Y
  obtain ⟨Z,u⟩ := Z
  cases X; cases Y; cases Z
  exact extract_seq r s u p q

def functor (n : Nat) : Ordinary.RelFun (Globular.source (n+1)) (relative n) where
  obj := enriched
  map := onMap
  one := identity
  mul := composition
  weak p := (dk p).mp

end
end WeakUnits.Cells.Native.Enrichment.Extraction
