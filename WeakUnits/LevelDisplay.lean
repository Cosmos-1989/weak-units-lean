module
public import WeakUnits.HomSections
public import WeakUnits.GlobularCriterion

@[expose] public section

/-! # The fixed-endpoint comparison in a marked display is an isomorphism -/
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

open Model (Level)

def level : Level A (n+1) :=
  ⟨T,fun _ x => M.pointAt G h p x⟩

namespace Fibres
variable {M G h p} {Y : A.Ends → Pre (theta n)}
    {q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b))}
    (b : M.Fibres G h p q)

def iso (e : A.Ends) (x : (theta n).Obj) :
    Pasting.SimpIso ((Y e).obj x) (((M.level G h p).Room e).obj x) where
  to := ⟨fun t => ⟨((b.view e).val x).app t,b.fits e t⟩,
    fun u t => Subtype.ext (((b.view e).val x).natural u t)⟩
  inv :=
    { app := fun t => b.read e t.val t.property
      natural := by
        intro m n u t
        apply b.one e x m
        exact (b.value e _ _).trans ((((b.view e).val x).natural u _).trans
          (congrArg (((T e.wall).obj (susp x)).act u) (b.value e _ _))).symm }
  left t := b.one e x _ (b.value e _ (b.fits e t))
  right t := Subtype.ext (b.value e _ t.property)

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
