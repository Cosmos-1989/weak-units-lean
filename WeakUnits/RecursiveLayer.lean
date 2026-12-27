module
public import WeakUnits.WeakUnitRecognition

@[expose] public section

/-! # One recursive step of the weak-unit condition, with no specified representatives -/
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

def IsIdentity (U : FamilyOf (n := n+1) (extend h N)) (a : B) (x : A.X a)
    (t : Cells.Hom (atoms N) x x) : Prop :=
  Acts (atoms N) ⟨d,h⟩ rfl (ClassOf (down U)) t

def UnitMarking (U : FamilyOf (n := n+1) (extend h N)) :=
  ∀ a (t : String N a (susp (theta n).pt)),
    (U a).has (0 : Fin (n+1)) t ↔
      ∃ x : A.X a, ∃ v : Cells.Hom (atoms N) x x, IsIdentity U a x v ∧
        String.bead (N := N) (x := (theta n).pt) v = t

structure LayerTest (U : FamilyOf (n := n+1) (extend h N)) (k : ProductCompatible (down U)) : Prop where
  closed : ∀ a, Closed h (down U) a
  units : ∀ a (x : A.X a), ∃ v : Cells.Hom (atoms N) x x, Weak h (closed a) k v
  marks : UnitMarking U

namespace LayerTest
variable (L : LayerTest U k)

def unit (x : A.X a) : Cells.Hom (atoms N) x x := (L.units a x).choose

theorem unit_acts (x : A.X a) : IsIdentity U a x (L.unit x) :=
  acts h _ k (L.units a x).choose_spec

theorem recognized (x : A.X a) (v : Cells.Hom (atoms N) x x) :
    Weak h (L.closed a) k v ↔ IsIdentity U a x v :=
  weak_iff h _ k (L.units a x).choose_spec v

def chosen (a : B) : Chosen (down U) a := fun x => entry (down U) (L.unit x)

def data (a : B) : Output h (L.closed a) (L.chosen a) :=
  build h (L.closed a) k _ (fun x => (L.units a x).choose_spec)

def target (a : B) := (table h (L.closed a)).target (L.chosen a)
def label (a : B) : Mor ((extend h N).space a) (restrict (site (n+1)) (L.target a)) :=
  (L.data a).label

theorem complete (a : B) : CompleteSegal (L.target a) := (L.data a).realized.complete

theorem dense (a : B) : Outer.DK.Dense (C := theta n) (X := L.target a) (point (L.label a)) :=
  essential h _ (L.data a)

theorem upper (t : String N a (susp (theta n).pt)) (v : (U a).has (0 : Fin (n+1)) t) :
    Boundary.Marked (L.target a) (0 : Fin (n+1))
      (((L.label a).val (susp (theta n).pt)).app (m := 0) t) := by
  obtain ⟨x,u,c,rfl⟩ := (L.marks _ _).mp v
  exact mark h _ (L.data a) x u (unique h _ k (L.units a x).choose_spec c)

end LayerTest

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
