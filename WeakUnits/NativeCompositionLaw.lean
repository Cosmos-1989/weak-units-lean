module
public import WeakUnits.NativeShapeSpan
public import WeakUnits.RealizedSpan

@[expose] public section

/-! # Compatibility of binary composition with the canonical hom comparison -/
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

open Rect.Prolong.Tables.MarkedTable (triple across mid)
open Rect.Prolong.Tables (oneLink)
open Outer.Action (pairs project inputs fromLeft fromRight multiply Witness)
variable (U) (w : Closed h (down U) a)

open Outer.Action (Computes)
open Pasting (HEquiv Homotopic)

theorem operation (x y z : A.X a) :
    ∃ m : Transform (tips U x y z) (realizedRoom U (bd x z)), Computes m := by
  have f : Pointwise (jointProj U x y z) :=
    Outer.Action.project_equiv _ _ _ _
      (Boundary.good (Realization.complete (U a)).fibrant (site (n+1)))
  have b := complete (bd x z) (Realization.insert (U a)) (Realization.complete _)
  obtain ⟨u,e⟩ := (f.local _ b).onto (jointOut U x y z).plain
  rw [← Transform.plain_forget u] at e
  exact ⟨Transform.forget u,e⟩

theorem compares_operation (x y z : A.X a)
    {m : Transform (tips U x y z) (realizedRoom U (bd x z))} (g : Computes m) :
    ((centre U x y z).maps (realizedRoom U (bd x z))).cls
      ((jointLeg U w x y z).thenMap m).plain =
      ((centre U x y z).maps (realizedRoom U (bd x z))).cls (finalLeg U w x y z).plain := by
  apply (Assembly.canonical (tag (down U) (triple x y z))).detect
    (complete (bd x z) (Realization.insert (U a)) (Realization.complete _))
  have j := congrArg (Realization.pre (jointLabel U w x y z) (realizedRoom U (bd x z))).components g
  rw [← multiply_label U w x y z]
  exact j

theorem computes_at (x y z : A.X a)
    {m : Transform (tips U x y z) (realizedRoom U (bd x z))} (g : Computes m) (t : (theta n).Obj) :
    Homotopic (((jointLeg U w x y z).val t).thenMap (m.val t)) ((finalLeg U w x y z).val t) :=
  Realization.at_shape (compares_operation U w x y z g) t

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
