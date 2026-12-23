module
public import WeakUnits.NativePointCriterion

@[expose] public section

/-! # Point resolutions with one top cell over each boundary -/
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

structure Resolved {K : System S (site n)} (V : FamilyOf K) : Prop where
  inhabited : ∀ b, Nonempty ((K.atShape (theta n).pt).X b)
  point : ∀ b, Point (V b)
  products : ProductCompatible V
  marked : ProductMarks V

def indiscrete (S : Signature B d) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

abbrev vertex (d : Nat) := indiscrete (Slice.signature d)

def top (S : Signature B d) : FamilyOf (n := 0) (Native.constant (indiscrete S) (site 0)) :=
  fun _ => ⟨fun j => Fin.elim0 j⟩

theorem base : Resolved (top S) := by
  refine ⟨fun _ => ⟨()⟩,?_,FourNerve.basis _,empty_products _⟩
  rintro b ⟨⟩
  exact HEquiv.cancel_left (ground_equivalence (top S) b (theta 0).pt)
    (show HEquiv (Pasting.identity (Pasting.discrete Unit))
      from ⟨Pasting.identity _,.refl _,.refl _⟩)

def lift (h : d < 4) (D : FamilyOf N) : FamilyOf (n := n+1) (extend h N) := fun a =>
  ⟨Fin.cases
    (fun t => ∃ x : A.X a, ∃ v : Cells.Hom (atoms N) x x,
      String.bead (N := N) (x := (theta n).pt) v = t)
    (fun i t =>
      let b := String.readBead N ((globes n).upper i) (a := a) t
      (D b.1).has i b.2)⟩

theorem lower (h : d < 4) (D : FamilyOf N) : down (lift h D) = D := rfl

variable {D : FamilyOf N} (c : Resolved D) (h : d < 4)
include c

theorem same (b : A.Ends) (u v : (atoms N).X b) : ClassOf D b u v :=
  (c.point b (theta n).pt).one (x := entry D u) (y := entry D v) rfl

theorem all_acts (v : Cells.Hom (atoms N) x x) :
    IsIdentity (lift h D) a x v :=
  ⟨fun _ _ => same c _ _ _,fun _ _ => same c _ _ _⟩

theorem loops : UnitMarking (lift h D) := by
  intro b t
  exact ⟨fun ⟨x,v,e⟩ => ⟨x,v,all_acts c h v,e⟩,fun ⟨x,v,_,e⟩ => ⟨x,v,e⟩⟩

theorem layer : LayerTest (lift h D) c.products := by
  refine ⟨fun a => high_marks (U := lift h D) c.marked a,?_,loops c h⟩
  intro a x
  obtain ⟨v⟩ := c.inhabited (bd x x)
  refine ⟨v,?_,?_,?_⟩
  · exact (computes h _ c.products v v).trans (same c _ _ _)
  · intro y t
    exact HEquiv.cancel_right (c.point (bd x y) t) (c.point (bd x y) t)
  · intro y t
    exact HEquiv.cancel_right (c.point (bd y x) t) (c.point (bd y x) t)

theorem step (g : ∀ b, Nonempty (A.X b)) : Resolved (lift h D) := by
  have k := layer c h
  refine ⟨?_,?_,k.products,up_products (loops c h) c.marked ?_⟩
  · intro b
    obtain ⟨x⟩ := g b
    exact ⟨String.point N x⟩
  · intro b
    obtain ⟨x⟩ := g b
    exact point_resolution x k.correct (fun y z => c.point (bd y z))
  intro i a b e p x y v w _ _
  exact all_acts c h _


end PointModel

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
