module
public import WeakUnits.GridLift

@[expose] public section

/-! # Compatible hom presentations for all fixed pairs in a selected family -/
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
variable {Y : A.Ends → Pre (theta n)}
    (q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b)))

abbrev suspendGrid (e : A.Ends) (t : ((G.diagrams e).obj x).obj r) :
    (((M.select G h).diagrams e.wall).obj (susp x)).obj r :=
  ⟨t.val.val,M.suspend G h (p := e.src) (q := e.tgt) _ t.property⟩

structure Fibres where
  view : ∀ e, Transform (Y e) (under (T e.wall))
  fits : ∀ (e : A.Ends) {x r} (t : ((Y e).obj x).obj r),
    (atPair (T e.wall) (M.pointAt G h p e.src) (M.pointAt G h p e.tgt) x).has
      (((view e).val x).app t)
  one : ∀ (e : A.Ends) x r, Function.Injective (@((view e).val x).app r)
  onto : ∀ (e : A.Ends) x {r} (t : ((T e.wall).obj (susp x)).obj r),
    (atPair (T e.wall) (M.pointAt G h p e.src) (M.pointAt G h p e.tgt) x).has t →
    ∃ v, ((view e).val x).app v = t
  agree : ∀ (e : A.Ends) {x r} (t : ((G.diagrams e).obj x).obj r),
    ((view e).val x).app (((q e).val x).app t) =
      ((p e.wall).val (susp x)).app (M.suspendGrid G h e t)

namespace Fibres
variable {M G h p q} (b : M.Fibres G h p q)

def read (e : A.Ends) {x : (theta n).Obj} {r : Nat}
    (t : ((T e.wall).obj (susp x)).obj r)
    (a : (atPair (T e.wall) (M.pointAt G h p e.src) (M.pointAt G h p e.tgt) x).has t) :=
  (b.onto e x t a).choose

theorem value (e : A.Ends) (t : ((T e.wall).obj (susp x)).obj r)
    (a : (atPair (T e.wall) (M.pointAt G h p e.src) (M.pointAt G h p e.tgt) x).has t) :
    ((b.view e).val x).app (b.read e t a) = t :=
  (b.onto e x t a).choose_spec

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
