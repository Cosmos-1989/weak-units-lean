module
public import WeakUnits.RecursiveFour
public import WeakUnits.CompositionAt

@[expose] public section

/-! # Edges of the labelled two-column diagram at arbitrary test shapes -/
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

def jointShape (s : Names (A.X a) 2) (v : Content N s t) (m : Nat) :=
  ((Realization.insert (U a)).val (block 2 t)).app (m := m) (pack s v)

theorem labelled_side (s : Names (A.X a) 2) (v : Content N s t) (m : Nat) (i : Face 1 2) :
    (((table h w).side s i).val t).app
      (((Realization.insert (tag (down U) s)).val t).app (m := m) v) =
      ((Realization.insert (down U (bd (sub s i 0) (sub s i 1)))).val t).app (m := m)
        (reduce h i _ ((site n).unit t) s v 0) := by
  let c := (table h w).cut i s
  let o := oneLink (down U) (pairAt A a) (sub s i)
  have b := Realization.natural (c.seq o)
  rw [Realization.send_comp] at b
  have k := congrArg (fun f => (Mor.val f t).app (m := m) v) b
  exact k

theorem inc_cell (e : A.Ends) (p : (N.atShape t).X e) (m : Nat) :
    ((inclusion U e).val t).app (((Realization.insert (down U e)).val t).app (m := m) p) =
      cell e (Realization.insert (U e.wall)) p m := by
  have k := congrArg (fun f => (Mor.val f t).app (m := m) p) (inclusion_agrees U e)
  exact k

theorem read_one (s : Names (A.X a) 2) (v : Content N s t) (i : Face 1 2) :
    (pack s v).along h (uniform i.val ((theta n).unit t)) (admissible i ((site n).unit t)) =
      String.bead (N := N) (b := bd (sub s i 0) (sub s i 1))
        (reduce h i _ ((site n).unit t) s v 0) := by
  apply String.ext
  · intro j l
    cases j with
    | zero => rfl
    | succ j =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
      rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem side_shape (s : Names (A.X a) 2) (v : Content N s t) (m : Nat) (i : Face 1 2) :
    ((realize (U a)).act (uniform i.val ((theta n).unit t))).app (jointShape U s v m) =
      (((inclusion U (bd (sub s i 0) (sub s i 1))).val t).app
        ((((table h w).side s i).val t).app
          (((Realization.insert (tag (down U) s)).val t).app (m := m) v))).val := by
  rw [labelled_side,inc_cell]
  exact ((Realization.insert (U a)).natural _ (admissible i ((site n).unit t))
    (n := m) (pack s v)).symm.trans
    (congrArg (((Realization.insert (U a)).val (susp t)).app (m := m)) (read_one (h := h) s v i))

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
