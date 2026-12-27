module
public import WeakUnits.JointSpines

@[expose] public section

/-! # The row comparison commutes with the original labels in every simplicial degree -/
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

    {h : d < directions} {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

namespace Joint
open Family.Mark (Tags Points bounds jointTarget UnitPath)
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along slice)
open Theta.Positive.Rect (block)
open Pasting (Simp Arrow HEquiv)
open Outer (arr dom cod one)
open Unital.Change (chosen obj forget atV)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)} {U : FamilyOf (n := n+1) (extend h N)}

local notation "D₀" => source l p
local notation "Y₀" => target l p

open Row (pieceLabel Columns Decomposition)
abbrev individual (b : A.Ends) := inner b (p b.wall)

def pairs (k : Nat) : Mor (sum (slots N l (k := k))) (restrict (site n) (Y₀ k)) :=
  Assembly.sumMap (fun s => productMap (fun w => individual p (bounds l s w)))

theorem labelled_column (s : Tags A l k) (t : ((slots N l s).obj x).obj r) (w : I × Fin k) :
    out l p (((lift l p).val (block k x)).app (assemble N l s t)) w =
      (((individual p (bounds l s w)).val x).app (t w)).val := by
  let f := Strings.column (block k x) w.2
  let u := Boundary.column_mem (site n) (block k x) w.2
  exact ((p (l w.1)).natural f u (n := r) (assemble N l s t w.1)).symm.trans
    (congrArg (((p (l w.1)).val _).app (m := r)) (column N l h s t w))

theorem aligned (k : Nat) :
    (combine N l h k).seq ((pieceLabel (lift l p) k).seq
      (Positive.arrow (site n) (projection l p k))) = pairs l p k :=
  Mor.ext fun _ _ t => congrArg (Sigma.mk t.1)
    (funext fun w => Subtype.ext (labelled_column l p t.1 t.2 w))

variable (U)
abbrev marks := productMarks (fun i => U (l i))
abbrev slotMarks (k : Nat) := Assembly.marks
  (fun s : Tags A l k => productMarks (fun w => down U (bounds l s w)))

theorem raises (k : Nat) :
    Columns (marks l U) (slotMarks l U k) (combine N l h k) := by
  intro j t v u i
  exact (congrArg ((U (l i)).has j.succ)
    (column N l h t.1 t.2 (i,u))).mpr (v (i,u))

def decompose (c : ∀ a, CompleteSegal (T a))
    (z : Assembly.stable (down U) (individual p)) (k : Nat) :
    Decomposition (marks l U) (lift l p) k :=
  let v : Assembly.succeeds (slotMarks l U k) (pairs l p k) :=
    Assembly.disjoint _ _ (fun s : Tags A l k => z (I × Fin k) (bounds l s))
  { src := sum (slots N l (k := k))
    dst := target l p k
    marks := slotMarks l U k
    map := pairs l p k
    left := combine N l h k
    right := projection l p k
    square := aligned l p k
    weak := combine_weak N l h k
    equiv := fun x => HEquiv.of_trivial (trivial l p c k x)
    columns := raises l U k
    valid := v.choose
    universal := v.choose_spec }

end Joint

end Labels
end Native
end
end WeakUnits.Cells
