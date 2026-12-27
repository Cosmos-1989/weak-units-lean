module
public import WeakUnits.RecursiveLayer

@[expose] public section

/-! # All the realized hom objects and their arbitrary products are preserved -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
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
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

namespace LayerTest
variable (L : LayerTest U k)

def homTarget (b : A.Ends) := room b (L.label b.wall)
def homLabel (b : A.Ends) : Mor (N.space b) (restrict (site n) (L.homTarget b)) :=
  inner b (L.label b.wall)

def compare (b : A.Ends) : Transform (realize (down U b)) (L.homTarget b) :=
  arrow h _ (L.data b.wall) b.src b.tgt

theorem comparison (b : A.Ends) : Pointwise (L.compare b) :=
  arrow_equiv h _ (L.data b.wall) b.src b.tgt

theorem labelled (b : A.Ends) :
    (insert (down U b)).seq (Positive.arrow (site n) (L.compare b)) = L.homLabel b :=
  agrees h _ (L.data b.wall) b.src b.tgt

theorem inner_complete (b : A.Ends) : CompleteSegal (L.homTarget b) :=
  Labels.complete b (L.label b.wall) (L.complete _)

theorem inner_stable : stable (down U) L.homLabel :=
  (Assembly.stable_comparison _ _ L.inner_complete L.compare L.comparison L.labelled).mp k

theorem inner_marked (b : A.Ends) : ((down U b).valid (L.homTarget b)).has (L.homLabel b).plain :=
  (Assembly.once (down U) _ L.inner_stable b).choose

theorem all_beads (v : String N a (susp t)) :
    ∃ (x y : A.X a) (s : (N.atShape t).X (bd x y)), String.bead (N := N) s = v := by
  refine ⟨_,_,v.cell (0 : Fin 1),String.ext ?_ ?_⟩
  · intro i b
    change i ≤ 1 at b
    cases i with
    | zero => rfl
    | succ i =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ b)
      rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem deeper (i : Fin n) (v : String N a (susp ((globes n).upper i)))
    (c : (U a).has i.succ v) :
    Boundary.Marked (L.target a) i.succ
      (((L.label a).val (susp ((globes n).upper i))).app (m := 0) v) := by
  obtain ⟨x,y,t,rfl⟩ := all_beads v
  have z := L.inner_marked (bd x y) i t c
  exact Boundary.Marked.post (Outer.Action.forget (C := theta n) (X := L.target a)
    (point (L.label a) x) (point (L.label a) y)) i z

theorem valid (a : B) : ((U a).valid (L.target a)).has (L.label a).plain := by
  intro i
  change Fin (n+1) at i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun t u => L.upper t u
  · exact fun t u => L.deeper j t u

end LayerTest

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
