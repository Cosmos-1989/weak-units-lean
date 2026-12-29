module
public import WeakUnits.NamedLayerMaps

@[expose] public section

/-! # Checking strict naturality by forgetting the prescribed endpoints -/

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

open Theta.Collapse.Wreath (susp)
namespace Layers
variable {P : B → Pre (theta (n+1))} {Q : C → Pre (theta (n+1))}
  {X : B → Space.{0} (n+1)} {Y : C → Space.{0} (n+1)}
  {p : ∀ b, Stage (P b) (X b)} {q : ∀ c, Stage (Q c) (Y c)} {σ : FaceMap S T}
  (w : Layers p q σ) {v : Step σ A D} {l : Names A P} {r : Names D Q}
  (h : w.Respects v l r) (b : A.Ends)

theorem theta_eq (t : (theta n).Obj) {k}
    (x : ((rooms (n := n) l b).obj t).obj k)
    (y : ((rooms (n := n) r (v.next.map b)).obj t).obj k)
    (e : ((w.top b.wall).val (susp t)).app x.val = y.val) :
    (((w.next h).top b).val t).app x = y :=
  Subtype.ext (((w.cut h b).theta_val t x).trans e)

theorem sets_eq (t : Shape n) {k}
    (x : (targets (mark p l) b).pt t k)
    (y : (targets (mark q r) (v.next.map b)).pt t k)
    (e : ((w.next h).sets b).app x = y) :
    (w.sets b.wall).app x.val = y.val :=
  ((w.cut h b).sets_val t x).symm.trans (congrArg Subtype.val e)

end Layers

end
end WeakUnits.Tamsamani.Named
