module
public import WeakUnits.TaggedProjection

@[expose] public section

/-! # Connecting the tagged coproduct with the full simultaneous spine -/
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

open Pasting.Over.Fields (Record)
abbrev base := Boundary.closed (site (n+1)) (jointTarget (T := T) l)

local notation "K₀" => base (T := T) l

def toSpine (k : Nat) (x : (theta n).Obj) :
    Map ((target l Y k).obj x) ((K₀).spans (block k x)).space where
  app t :=
    { key := ⟨(),fun j => (M.choice G h l p).app (t.1 j),fun _ => rfl⟩
      item := fun j i => ((b.view (bounds l t.1 (i,j))).val x).app (t.2 (i,j))
      fits := fun j => Boundary.Pair.ext
        (funext fun i => (b.fits (bounds l t.1 (i,j)) (t.2 (i,j))).1)
        (funext fun i => (b.fits (bounds l t.1 (i,j)) (t.2 (i,j))).2) }
  natural u t := Record.ext
    (Record.ext rfl (fun j => (M.choice G h l p).natural u (t.1 j)))
    (fun j => funext fun i => ((b.view (bounds l t.1 (i,j))).val x).natural u (t.2 (i,j)))

theorem square (t : ((D₀ k).obj x).obj r) :
    ((K₀).spine (block k x)).map.app t.val = (b.toSpine l k x).app (b.split l t) :=
  Record.ext (Record.ext rfl (fun j => (t.atTag 0 j).symm))
    (fun j => funext fun i => (b.recover l t (i,j)).symm)

def enter (v : ((target l Y k).obj x).obj r)
    (t : ((jointTarget (T := T) l).obj (block k x)).obj r)
    (e : ((K₀).spine (block k x)).map.app t = (b.toSpine l k x).app v) :
    ((D₀ k).obj x).obj r :=
  ⟨t,fun _ => v.1,fun _ j => congrArg (fun w => w.key.item j) e.symm⟩

theorem split_enter (v : ((target l Y k).obj x).obj r)
    (t : ((jointTarget (T := T) l).obj (block k x)).obj r)
    (e : ((K₀).spine (block k x)).map.app t = (b.toSpine l k x).app v) :
    b.split l (b.enter l v t e) = v := by
  apply congrArg (Sigma.mk v.1)
  funext w
  apply b.one (bounds l v.1 w) x r
  exact (b.recover l (b.enter l v t e) w).trans
    (congrArg (fun a => a.item w.2 w.1) e)

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
