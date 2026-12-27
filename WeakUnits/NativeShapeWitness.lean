module
public import WeakUnits.NativeShapeSides

@[expose] public section

/-! # Positive labels lift to the composition span of the completed target -/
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

variable (x y z : A.X a)

abbrev centre := mid (down U) (pairAt A a) x y z
abbrev tips := inputs (realize (U a)) (atObj U x) (atObj U y) (atObj U z)
abbrev witnessSpace := pairs (realize (U a)) (atObj U x) (atObj U y) (atObj U z)
abbrev jointProj := project (realize (U a)) (atObj U x) (atObj U y) (atObj U z)
abbrev jointOut := multiply (realize (U a)) (atObj U x) (atObj U y) (atObj U z)

def leftLeg : Transform (centre U x y z) (realizedRoom U (bd x y)) :=
  ((table h w).fst x y z).thenMap (inclusion U (bd x y))

def rightLeg : Transform (centre U x y z) (realizedRoom U (bd y z)) :=
  ((table h w).snd x y z).thenMap (inclusion U (bd y z))

def finalLeg : Transform (centre U x y z) (realizedRoom U (bd x z)) :=
  ((table h w).out x y z).thenMap (inclusion U (bd x z))

def named (v : Content N (triple x y z) t) (m : Nat) : ((centre U x y z).obj t).obj m :=
  ((Realization.insert (tag (down U) (triple x y z))).val t).app (m := m) v

def jointCell (v : Content N (triple x y z) t) (m : Nat) :
    ((witnessSpace U x y z).obj t).obj m where
  entry := (((leftLeg U w x y z).val t).app (named U x y z v m),
    ((rightLeg U w x y z).val t).app (named U x y z v m))
  shape := jointShape U (triple x y z) v m
  left := by
    change ((realize (U a)).act (column (block 2 t) (0 : Fin 2))).app _ = _
    rw [column_square]
    exact side_shape U w (triple x y z) v m (unitStep (0 : Fin 2))
  right := by
    change ((realize (U a)).act (column (block 2 t) (1 : Fin 2))).app _ = _
    rw [column_square]
    exact side_shape U w (triple x y z) v m (unitStep (1 : Fin 2))

theorem joint_result (v : Content N (triple x y z) t) (m : Nat) :
    ((jointOut U x y z).val t).app (jointCell U w x y z v m) =
      ((finalLeg U w x y z).val t).app (named U x y z v m) :=
  Subtype.ext (side_shape U w (triple x y z) v m across)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
