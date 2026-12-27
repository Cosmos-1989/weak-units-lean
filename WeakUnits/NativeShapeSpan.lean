module
public import WeakUnits.NativeShapeWitness

@[expose] public section

/-! # A natural composition witness on the positive row diagram -/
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

abbrev jointInsert := Realization.insert (tag (down U) (triple x y z))

def jointLeg : Transform (centre U x y z) (tips U x y z) :=
  (leftLeg U w x y z).pair (rightLeg U w x y z)

theorem pull_joint (f : (theta n).hom r t) (p : (site n).has f)
    (s : Names (A.X a) 2) (v : Content N s t) :
    pack s (((RowAt N s).act f p).app (m := 0) v) =
      (pack s v).along h (uniform (Pasting.Arrow.ident 2) f) (admissible (ord.one (2 : Nat)) p) := by
  have c : ((RowAt N s).act f p).app (m := 0) v = reduce h (ord.one (2 : Nat)) f p s v :=
    (funext (reduce_inner h f p s (N := N) v)).symm
  rw [c]
  rfl

def jointLabel : Mor (RowAt N (triple x y z)) (restrict (site n) (witnessSpace U x y z)) where
  val t :=
    { app := fun v => jointCell U w x y z (t := t) v _
      natural := by
        intro i j f v
        apply Witness.ext
        · exact (((jointInsert U x y z).seq (Positive.arrow (site n) (jointLeg U w x y z))).val t).natural f v
        · exact ((Realization.insert (U a)).val (block 2 t)).natural f (pack (triple x y z) v) }
  natural := by
    intro r t m f p v
    apply Witness.ext
    · exact ((jointInsert U x y z).seq (Positive.arrow (site n) (jointLeg U w x y z))).natural f p v
    · refine (congrArg (((Realization.insert (U a)).val (block 2 r)).app (m := m))
        (pull_joint (h := h) f p (triple x y z) (N := N) v)).trans ?_
      exact (Realization.insert (U a)).natural _ (admissible (ord.one (2 : Nat)) p) (pack (triple x y z) v)

theorem project_label :
    (jointLabel U w x y z).seq (Positive.arrow (site n) (jointProj U x y z)) =
      (jointInsert U x y z).seq (Positive.arrow (site n) (jointLeg U w x y z)) := rfl

theorem multiply_label :
    (jointLabel U w x y z).seq (Positive.arrow (site n) (jointOut U x y z)) =
      (jointInsert U x y z).seq (Positive.arrow (site n) (finalLeg U w x y z)) :=
  Mor.ext fun _ m v => joint_result U w x y z v m

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
