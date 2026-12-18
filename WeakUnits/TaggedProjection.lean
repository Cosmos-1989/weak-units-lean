module
public import WeakUnits.TaggedColumns

@[expose] public section

/-! # Naturality of the map to the coproduct of assigned hom diagrams -/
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

local notation "D₀" => source (p := p) l

theorem vertical {m : Nat} (t : ((D₀ k).obj x).obj r) (u : Pasting.Arrow m r) :
    b.split l (((D₀ k).obj x).act u t) =
      ((target l Y k).obj x).act u (b.split l t) := by
  apply congrArg (Sigma.mk (t.tag 0))
  funext w
  let e := bounds l (t.tag 0) w
  apply b.one e x m
  exact (b.recover l (((D₀ k).obj x).act u t) w).trans ((((T (l w.1)).act (column (block k x) w.2)).natural u
    (t.val w.1)).trans
      ((((b.view e).val x).natural u _).trans
        (congrArg (((T (l w.1)).obj (susp x)).act u) (b.recover l t w))).symm)

theorem horizontal (t : ((D₀ k).obj y).obj r) (f : (theta n).hom x y) :
    b.split l (((D₀ k).act f).app t) =
      ((target l Y k).act f).app (b.split l t) := by
  apply congrArg (Sigma.mk (t.tag 0))
  funext w
  let e := bounds l (t.tag 0) w
  let D := T (l w.1)
  apply b.one e x r
  refine (b.recover l (((D₀ k).act f).app t) w).trans ?_
  exact (D.comp (column (block k x) w.2) (expandMap f k) (t.val w.1)).trans
    ((congrArg (fun z => (D.act z).app (t.val w.1)) (Theta.Positive.Row.column_square f w.2)).trans
      ((D.comp (up f) _ _).symm.trans (((b.view e).natural f _).trans
        (congrArg (D.act (up f)).app (b.recover l t w))).symm))

def projection (k : Nat) : Transform (D₀ k) (target l Y k) where
  val _ := ⟨fun t => b.split l t,fun u t => b.vertical l t u⟩
  natural f t := b.horizontal l t f

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
