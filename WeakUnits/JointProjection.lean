module
public import WeakUnits.JointLift

@[expose] public section

/-! # Each suspended column lands in the required hom diagram -/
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

open Outer.Action (atPair)

def out (t : ((D₀ k).obj x).obj r) (w : I × Fin k) :
    ((T (l w.1)).obj (susp x)).obj r :=
  ((T (l w.1)).act (Strings.column (block k x) w.2)).app (t.val w.1)

theorem match_ends (t : ((D₀ k).obj x).obj r) (w : I × Fin k) :
    (atPair (T (l w.1)) (point (p (l w.1)) (t.tag 0 w.2.castSucc w.1))
      (point (p (l w.1)) (t.tag 0 w.2.succ w.1)) x).has (out l p t w) := by
  let i := w.1
  let j := w.2
  let D := T (l i)
  constructor
  · exact (D.comp (Strings.source x) (Strings.column (block k x) j) (t.val i)).trans
      ((congrArg (fun f => (D.act f).app (t.val i)) (edge_left (X := block k x) j ((theta n).unit x))).trans
        (congrFun (t.atTag 0 j.castSucc) i).symm)
  exact (D.comp (Strings.target x) (Strings.column (block k x) j) (t.val i)).trans
    ((congrArg (fun f => (D.act f).app (t.val i)) (edge_right (X := block k x) j ((theta n).unit x))).trans
      (congrFun (t.atTag 0 j.succ) i).symm)


def split (t : ((D₀ k).obj x).obj r) : ((Y₀ k).obj x).obj r :=
  ⟨t.tag 0,fun w => ⟨out l p t w,match_ends l p t w⟩⟩

theorem vertical {m : Nat} (t : ((D₀ k).obj x).obj r) (u : Pasting.Arrow m r) :
    split l p (((D₀ k).obj x).act u t) = ((Y₀ k).obj x).act u (split l p t) :=
  congrArg (Sigma.mk (t.tag 0)) (funext fun w => Subtype.ext
    (((T (l w.1)).act (Strings.column (block k x) w.2)).natural u (t.val w.1)))

theorem natural (t : ((D₀ k).obj y).obj r) (f : (theta n).hom x y) :
    split l p (((D₀ k).act f).app t) = ((Y₀ k).act f).app (split l p t) := by
  apply congrArg (Sigma.mk (t.tag 0))
  funext w
  let D := T (l w.1)
  apply Subtype.ext
  exact (D.comp (Strings.column (block k x) w.2) (expandMap f k) (t.val w.1)).trans
    ((congrArg (fun z => (D.act z).app (t.val w.1)) (Row.column_square f w.2)).trans
      (D.comp (up f) _ _).symm)

def projection (k : Nat) : Transform (D₀ k) (Y₀ k) where
  val _ := ⟨fun t => split l p t,fun u t => vertical l p t u⟩
  natural f t := natural l p t f

end Joint

end Labels
end Native
end
end WeakUnits.Cells
