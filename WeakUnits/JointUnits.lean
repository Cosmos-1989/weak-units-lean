module
public import WeakUnits.JointSquare
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Unit paths cover the product with discrete object names -/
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

open Pasting.Arc (atEnd)
open Theta.Positive.Row (CoversUnits)
open Unital.Change (Labels)
variable (U)

def Represents := ∀ a (v : A.X a), ∃ t : (atoms N).X (bd v v),
  (U a).has (0 : Fin (n+1)) (String.bead (N := N) (x := (theta n).pt) t) ∧
    UnitPath (C := theta n) (T a) (point (p a) v)
      (((p a).val (susp (theta n).pt)).app (String.bead (N := N) (x := (theta n).pt) t))

theorem loop_tag {v : A.X a} (t : (atoms N).X (bd v v)) (j : Fin 2) :
    tag (String.bead (N := N) (x := (theta n).pt) t) j = v :=
  Unital.Extension.Pin.pair_cases (q := fun i =>
    tag (String.bead (N := N) (x := (theta n).pt) t) i = v) rfl rfl j

theorem tag_val (x : (ob (changed l p)).obj 0) :
    x.val = (fun i => point (p (l i)) (x.tag 0 0 i)) := by
  let U := jointTarget (T := T) l
  have a : (atV U (pt (theta n)) 0).app x.val = x.val :=
    (congrArg (fun z => (U.act z).app x.val) (vertex_pt (C := theta n))).trans (U.ident _)
  exact a.symm.trans ((x.atTag 0 0).symm.trans ((ob U).constant_zero _))

theorem covers (z : Represents p U) :
    CoversUnits (marks l U) (lift l p) := by
  intro x
  let v := x.tag 0 0
  have s (i : I) := z (l i) (v i)
  let a (i : I) := String.bead (N := N) (x := (theta n).pt) (s i).choose
  have w (i : I) := (s i).choose_spec.2
  let t : (arr (changed l p)).obj 1 :=
    ⟨fun i => (w i).choose,fun _ _ => v,
      fun _ j => funext fun i => ((w i).choose_spec.2.2 j).symm⟩
  refine ⟨a,fun i => (s i).choose_spec.1,?_⟩
  have u : atEnd t 0 = ((lift l p).val (susp (theta n).pt)).app a := by
    exact Labels.ext (funext fun i => (w i).choose_spec.1)
      (fun _ j => funext fun i => (loop_tag (N := N) (s i).choose j).symm)
  have b : atEnd t 1 = (Outer.one (changed l p)).app x := by
    apply Labels.ext
    · exact (funext fun i => (w i).choose_spec.2.1).trans
        (congrArg (Outer.one (jointTarget (T := T) l)).app (tag_val l p x).symm)
    intro i j
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  exact (congrArg (arr (changed l p)).cls u).symm.trans
    ((Pasting.Arc.same t).trans (congrArg (arr (changed l p)).cls b))

end Joint

end Labels
end Native
end
end WeakUnits.Cells
