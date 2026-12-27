module
public import WeakUnits.JointUnits

@[expose] public section

/-! # Product stability from recursive hom presentations and density on components -/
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

def Dense := ∀ a, Outer.DK.Dense (X := T a) (C := theta n) (point (p a))

theorem local_onto (c : ∀ a, CompleteSegal (T a)) (w : Dense p) :
    Realization.Local (n := n+1) (forget (choice l p)) := by
  let X := jointTarget (T := T) l
  let α : Points A l → (ob (C := theta n) X).obj 0 := fun v i => point (p (l i)) (v i)
  apply Outer.DK.dense_cover (X := X) α (Assembly.complete (fun i => c (l i))).fibrant
  intro x
  let v : Points A l := fun i => (w (l i) (x i)).choose
  exact ⟨v,Pasting.Families.equal (E := fun i => ob (C := theta n) (T (l i)))
    (fun i => object_kan (c (l i)).fibrant.injective _)
    (fun i => (w (l i) (x i)).choose_spec)⟩

theorem step (c : ∀ a, CompleteSegal (T a))
    (d : ∀ a, ((U a).valid (T a)).has (p a).plain)
    (w : Dense p) (u : Represents p U)
    (z : Assembly.stable (down U) (individual p)) : Assembly.stable U p := by
  intro I l
  have y := Assembly.valid_product (fun i => U (l i)) (fun i => p (l i))
    (fun i => d (l i)) (fun i => c (l i))
  exact ⟨y,Theta.Positive.Row.from_rows (marks l U) (lift l p) (forget (choice l p)) y
    (covers l p U u) (local_onto l p c w) (decompose l p U c z)⟩

end Joint

end Labels
end Native
end
end WeakUnits.Cells
