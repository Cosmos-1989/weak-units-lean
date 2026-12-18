module
public import WeakUnits.GridFibres

@[expose] public section

/-! # Reading a horizontal row of the lifted target in the prescribed hom diagrams -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

open Outer (ob arr dom cod one)
open Unital.Change (chosen obj forget atV)
open Disks (globes)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)}

open Outer.Action (atPair)
open Boundary (under)
open Theta.Positive.Row (slice)
variable {Y : A.Ends → Pre (theta n)}
    (q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b)))
namespace Fibres
variable {M G h p q} (b : M.Fibres G h p q)

abbrev source (k : Nat) := slice (M.changed G h l p) k
abbrev target (Y : A.Ends → Pre (theta n)) (k : Nat) :=
  fullSum (fun s : Tags A l k => fullProd (fun w => Y (bounds l s w)))

local notation "D₀" => source (p := p) l

def out (t : ((D₀ k).obj x).obj r) (w : I × Fin k) :
    ((T (l w.1)).obj (susp x)).obj r :=
  ((T (l w.1)).act (column (block k x) w.2)).app (t.val w.1)

theorem match_ends (t : ((D₀ k).obj x).obj r) (w : I × Fin k) :
    (atPair (T (l w.1)) (M.pointAt G h p (t.tag 0 w.2.castSucc w.1))
      (M.pointAt G h p (t.tag 0 w.2.succ w.1)) x).has (out l t w) := by
  let i := w.1
  let j := w.2
  let D := T (l i)
  constructor
  · exact (D.comp (Strings.source x) (column (block k x) j) (t.val i)).trans
      ((congrArg (fun f => (D.act f).app (t.val i)) (edge_left (X := block k x) j ((theta n).unit x))).trans
        (congrFun (t.atTag 0 j.castSucc) i).symm)
  exact (D.comp (Strings.target x) (column (block k x) j) (t.val i)).trans
    ((congrArg (fun f => (D.act f).app (t.val i)) (edge_right (X := block k x) j ((theta n).unit x))).trans
      (congrFun (t.atTag 0 j.succ) i).symm)

def split (t : ((D₀ k).obj x).obj r) : ((target l Y k).obj x).obj r :=
  ⟨t.tag 0,fun w => b.read (bounds l (t.tag 0) w) (out l t w) (match_ends l t w)⟩

theorem recover (t : ((D₀ k).obj x).obj r) (w : I × Fin k) :
    ((b.view (bounds l (t.tag 0) w)).val x).app ((b.split l t).2 w) = out l t w :=
  b.value _ _ (match_ends l t w)

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
