module
public import WeakUnits.TaggedLifting

@[expose] public section

/-! # The prescribed hom labels give exactly the square on each horizontal row -/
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

open Theta.Positive.Row (pieceLabel)

def pairs (k : Nat) :
    Mor (sum (M.slots G l (k := k))) (restrict (site n) (target l Y k)) :=
  Assembly.sumMap (fun s => productMap (fun w => q (bounds l s w)))

theorem split_eq (t : ((D₀ k).obj x).obj r) (v : ((target l Y k).obj x).obj r)
    (e : t.tag 0 = v.1)
    (g : ∀ w, out l t w = ((b.view (bounds l v.1 w)).val x).app (v.2 w)) :
    b.split l t = v := by
  obtain ⟨s,z⟩ := v
  change t.tag 0 = s at e
  subst s
  apply congrArg (Sigma.mk (t.tag 0))
  funext w
  apply b.one
  exact (b.recover l t w).trans (g w)

theorem column (s : Tags A l k) (t : ((M.slots G l s).obj x).obj r) (w : I × Fin k) :
    out l (((M.liftMap G h l p).val (block k x)).app (M.assembleGrid G h l s t)) w =
      ((b.view (bounds l s w)).val x).app (((q (bounds l s w)).val x).app (t w)) := by
  let f := Strings.column (block k x) w.2
  let u := Boundary.column_mem (site n) (block k x) w.2
  have z : (((M.select G h).diagrams (l w.1)).act f u).app
      (M.assembleGrid G h l s t w.1) = M.suspendGrid G h (bounds l s w) (t w) :=
    Subtype.ext (M.column_assembly G h l s t w.1 w.2)
  exact ((p (l w.1)).natural f u (M.assembleGrid G h l s t w.1)).symm.trans
    ((congrArg ((p (l w.1)).val _).app z).trans (b.agree (bounds l s w) (t w)).symm)

theorem compatibility (k : Nat) :
    (M.combine G h l k).seq ((pieceLabel (M.liftMap G h l p) k).seq
      (arrow (site n) (b.projection l k))) = pairs (q := q) l k :=
  Mor.ext fun _ _ t => b.split_eq l _ _ (M.lift_tag G h l p t.1 t.2) (b.column l t.1 t.2)

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
