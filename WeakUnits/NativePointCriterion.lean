module
public import WeakUnits.NativeZeroSelection
public import WeakUnits.DiscreteCompleteness

@[expose] public section

variable {width : Nat}

/-! # Recognition of a point resolution from nonempty objects and contractible homs -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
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
    {h : d < width} {T : Pre (theta (n+1))} {e : A.Ends}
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

open Theta.Positive.Selector

open Pasting (HEquiv discrete)
open Pasting.Translation (IsPoint hold)
open Assembly.Sums (disc discrete_complete)

def forgetAll (T : Pre (theta n)) : Transform T (disc (theta n) Unit) :=
  ⟨fun _ => hold _ (A := discrete Unit) (),fun _ _ => rfl⟩

theorem terminal_hom (t : (theta n).Obj)
    (r s : (ob (C := theta n) (disc (theta (n+1)) Unit)).obj 0) :
    IsPoint ((hom (C := theta n) (disc (theta (n+1)) Unit) r s).obj t) := by
  cases r
  cases s
  refine HEquiv.of_trivial (Pasting.TrivialFibration.of_bijective ?_ ?_)
  · exact fun _ _ _ _ => Subtype.ext (Subsingleton.elim (α := Unit) _ _)
  intro l y
  exact ⟨⟨(),rfl,rfl⟩,Subsingleton.elim (α := Unit) _ _⟩

theorem point_resolution (u : A.X a) (c : Correct U)
    (w : ∀ x y : A.X a, Point (down U (bd x y))) : Point (U a) := by
  let f := forgetAll (realize (U a))
  apply (Outer.DK.dense_criterion f (fun x : A.X a => atObj U x)
    (Realization.complete _) (discrete_complete _ _) (dense (U a))).mpr
  refine ⟨fun _ => ⟨u,rfl⟩,?_⟩
  intro x y t
  have e : IsPoint ((realizedRoom U (bd x y)).obj t) :=
    HEquiv.cancel_left (c (bd x y) t) (w x y t)
  exact HEquiv.cancel_right (terminal_hom t (Outer.DK.sends f (atObj U x))
    (Outer.DK.sends f (atObj U y))) e

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
