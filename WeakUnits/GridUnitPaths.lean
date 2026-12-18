module
public import WeakUnits.GridDecomposition

@[expose] public section

/-! # Choosing one edge in the identity component at each prescribed pair -/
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

variable {Y : A.Ends → Pre (theta n)}
    (q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b)))
    (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))
    (E : ∀ e, Marking (globes n) (G.diagrams e))
open Theta.Positive.Row (Columns Decomposition)
open Outer (CompleteSegal)

open Pasting.Arc (atEnd)
def UnitPath {C : Cat} (K : Pre (wreath C)) (x : (ob K).obj 0) (t : (arr K).obj 0) :=
  ∃ u : (arr K).obj 1, atEnd u 0 = t ∧ atEnd u 1 = (Outer.one K).app x ∧
    ∀ j, (atV K (susp C.pt) j).app u = (ob K).constant x 1

theorem unitPath_of_same {C : Cat} {W : Wide C} {K : Pre (wreath C)} {Z : Simp}
    {E : Boundary (restrict W.step K) Z} {x : (ob K).obj 0} {t : (arr K).obj 0}
    (f : Pasting.KanFibration (Outer.edgeBase E))
    (w : Outer.Same E t ((Outer.one K).app x)) : UnitPath K x t := by
  obtain ⟨u,l,r,v⟩ := w.compress f
  have g := Outer.still_ends (A := E) v 1
  refine ⟨u,l,r,fun j => ?_⟩
  change Fin 2 at j
  have a : j = 0 ∨ j = 1 := by omega
  rcases a with rfl|rfl
  · exact g.1.trans (congrArg (fun z => (ob K).constant z 1)
      ((congrArg (dom K).app r).trans (Outer.dom_one _)))
  exact g.2.trans (congrArg (fun z => (ob K).constant z 1)
    ((congrArg (cod K).app r).trans (Outer.cod_one _)))

abbrev Loops (v : A.X a) := ((G.diagrams (Ends v v)).obj (theta n).pt).obj 0

abbrev loopGrid (v : A.X a) (t : M.Loops G v) :=
  M.suspendGrid G h (Ends v v) (x := (theta n).pt) t

def RepresentsUnits := ∀ a (v : A.X a), ∃ t : M.Loops G v,
  (D a).has (0 : Fin (n+1)) (M.loopGrid G h v t) ∧
    UnitPath (C := theta n) (T a) (M.pointAt G h p v)
      (((p a).val (susp (theta n).pt)).app (M.loopGrid G h v t))

theorem both_tags (v : A.X a) (t : M.Loops G v) (j : Fin 2) :
    M.vertexAt G h (R := susp (theta n).pt) (M.loopGrid G h v t) j = v := by
  apply M.one
  refine (M.node_eq G h _).trans ?_
  have a : j = 0 ∨ j = 1 := by omega
  rcases a with rfl|rfl
  · exact t.val.property.1
  exact t.val.property.2

end Mark
end
end Family
end WeakUnits.Cells
