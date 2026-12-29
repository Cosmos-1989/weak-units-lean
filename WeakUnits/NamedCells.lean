module
public import WeakUnits.NamedStageMaps

@[expose] public section

/-! # Reading labels uniformly in every degree, including degree zero -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section


def cell {n} {P : Pre (theta n)} {X : Space.{0} n} (p : Stage P X) : Vertex P → Obj X :=
  match n,P,X,p with
  | 0,_,_,p => Fibres.label p.rect p.link
  | _+1,_,_,p => read p

section
variable {n : Nat} {P Q : Pre (theta n)} {X Y : Space.{0} n}
    {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}

theorem classify (p : Stage P X) :
    StrictMap.OnFibre (cell p) (Pasting.ConnectedBy (P.obj (theta n).pt)) (Eqv X) := by
  cases n with
  | zero =>
    exact ⟨fun x y => Pasting.connectedBy_iff.trans (Fibres.label_iff p.rect p.link x y).symm,
      Fibres.label_onto p.rect p.link⟩
  | succ n => exact ⟨fun x y => (read_iff p x y).symm,hits p⟩

theorem identifies {D : Type} {R : D → D → Prop} (p : Stage P X) (v : D → Vertex P)
    (w : StrictMap.OnFibre v R (Pasting.ConnectedBy (P.obj (theta n).pt))) :
    StrictMap.OnFibre (fun x => cell p (v x)) R (Eqv X) := by
  refine ⟨fun x y => (w.detects x y).trans ((classify p).detects _ _),?_⟩
  intro z
  obtain ⟨y,h⟩ := (classify p).onto z
  obtain ⟨x,e⟩ := w.onto y
  exact ⟨x,Recursive.Essential.trans (((classify p).detects _ _).mp e) h⟩

theorem Map.on_cells (s : Map p q f g) (x : Vertex P) :
    g.app (Named.cell p x) = Named.cell q ((f.val (theta n).pt).app x) := by
  cases n with
  | zero => exact Fibres.label_arrow s.square s.cell x
  | succ n => exact s.natural x

end

theorem last {P : Pre (theta 0)} {X : Space.{0} 0}
    {D : Type} (p : Stage P X) (v : D → Vertex P)
    (w : StrictMap.OnFibre v Eq (Pasting.ConnectedBy (P.obj (theta 0).pt))) :
    Function.Injective (fun x => cell p (v x)) ∧
    Function.Surjective (fun x => cell p (v x)) :=
  ⟨fun {x y} h => ((identifies p v w).detects x y).mpr h,(identifies p v w).onto⟩

end
end WeakUnits.Tamsamani.Named
