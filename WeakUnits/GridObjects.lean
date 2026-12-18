module
public import WeakUnits.GridEquivalence
public import WeakUnits.DiscreteObjects

@[expose] public section

/-! # Object tags from the positive vertices of a simultaneous grid -/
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

abbrev nodeGrid (v : A.X a) : (((M.select G h).diagrams a).obj (pt (theta n))).obj r :=
  ⟨_,M.point G h v⟩

def nodeAt (t : (((M.select G h).diagrams a).obj (pt (theta n))).obj r) : A.X a :=
  ((M.point_iff G h t.val).mp t.property).choose

theorem node_eq (t : (((M.select G h).diagrams a).obj (pt (theta n))).obj r) :
    M.val (M.nodeAt G h t) = t.val :=
  ((M.point_iff G h t.val).mp t.property).choose_spec

def vertexAt (t : (((M.select G h).diagrams a).obj R).obj r) (j : Fin (R.len+1)) :
    A.X a :=
  M.nodeAt G h ((Boundary.atPoint ((M.select G h).diagrams a) R j).app t)

theorem vertex_act (f : Theta.Hom R H) (u : (site n).step.has f)
    (t : (((M.select G h).diagrams a).obj H).obj r) (j : Fin (R.len+1)) :
    M.vertexAt G h (R := R) ((((M.select G h).diagrams a).act f u).app t) j =
      M.vertexAt G h (R := H) t (Unital.Ordinal.atVertex f.outer j) := by
  apply M.one
  unfold vertexAt
  erw [node_eq,node_eq]
  exact ((F.nerve a).comp _ f t.val).trans
    (congrArg (fun g => (F.nerve a).res g t.val) (vertex_mul f _ _))

theorem vertex_slot (s : Tags A l k) (v : ((M.slots G l s).obj x).obj r)
    (i : I) (j : Fin (k+1)) :
    M.vertexAt G h (R := block k x) (M.assembleGrid G h l s v i) j = s j i :=
  M.one _ ((M.node_eq G h _).trans (M.vertex_assembly G h l s v i j))

def pointAt (v : A.X a) : (ob (C := theta n) (T a)).obj 0 :=
  ((p a).val _).app (M.nodeGrid G h v)

abbrev jointTarget := fullProd (fun i => T (l i))

def choice : Map (Pasting.discrete (Points A l)) (ob (C := theta n) (jointTarget (T := T) l)) :=
  chosen (X := jointTarget (T := T) l) (fun v i => M.pointAt G h p (v i))

end Mark
end
end Family
end WeakUnits.Cells
