module
public import WeakUnits.JointProjection

@[expose] public section

/-! # Spine lifting for the product with discrete object names -/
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

local notation "D₀" => source l p
local notation "Y₀" => target l p

open Pasting.Over.Fields (Record)
abbrev base := Boundary.closed (site (n+1)) (jointTarget (T := T) l)
local notation "K₀" => base (T := T) l

def toSpine (k : Nat) (x : (theta n).Obj) :
    Pasting.Map ((Y₀ k).obj x) ((K₀).spans (block k x)).space where
  app t :=
    { key := ⟨(),fun j => (choice l p).app (t.1 j),fun _ => rfl⟩
      item := fun j i => (t.2 (i,j)).val
      fits := fun j => Boundary.Pair.ext
        (funext fun i => (t.2 (i,j)).property.1)
        (funext fun i => (t.2 (i,j)).property.2) }
  natural u t := Record.ext
    (Record.ext rfl (fun j => (choice l p).natural u (t.1 j))) (fun _ => rfl)

theorem square (t : ((D₀ k).obj x).obj r) :
    ((K₀).spine (block k x)).map.app t.val = (toSpine l p k x).app (split l p t) :=
  Record.ext (Record.ext rfl (fun j => (t.atTag 0 j).symm)) (fun _ => rfl)

def enter (v : ((Y₀ k).obj x).obj r)
    (t : ((jointTarget (T := T) l).obj (block k x)).obj r)
    (e : ((K₀).spine (block k x)).map.app t = (toSpine l p k x).app v) :
    ((D₀ k).obj x).obj r :=
  ⟨t,fun _ => v.1,fun _ j => congrArg (fun w => w.key.item j) e.symm⟩

theorem split_enter (v : ((Y₀ k).obj x).obj r)
    (t : ((jointTarget (T := T) l).obj (block k x)).obj r)
    (e : ((K₀).spine (block k x)).map.app t = (toSpine l p k x).app v) :
    split l p (enter l p v t e) = v :=
  congrArg (Sigma.mk v.1) (funext fun w => Subtype.ext (congrArg (fun a => a.item w.2 w.1) e))

open Pasting (PartialMap TrivialFibration val_eq)
theorem trivial (c : ∀ a, CompleteSegal (T a)) (k : Nat) (x : (theta n).Obj) :
    TrivialFibration ((projection l p k).val x) := by
  intro K U V u a d r
  let f := (forget (choice l p)).val (block k x)
  have g : Boundary.Good (K₀) (Support.thetaSystem n).wreathSystem :=
    Boundary.good (Assembly.complete (fun i => c (l i))).fibrant _
  obtain ⟨s,t,e⟩ := g.spinal (block k x) u (a.post f) (d.post (toSpine l p k x))
    (PartialMap.ext fun z h => (square l p (a.val z h)).trans
      (congrArg (toSpine l p k x).app (val_eq r z h)))
  let v : PartialMap V ((D₀ k).obj x) :=
    { val := fun z j => enter l p (d.val z j) (s.val z j) (val_eq e z j)
      natural := fun w z j => Unital.Change.Labels.ext (s.natural w z j)
        (fun _ _ => congrFun (congrArg Sigma.fst (d.natural w z j)) _) }
  exact ⟨v,PartialMap.ext fun z j => Unital.Change.Labels.ext (val_eq t z j)
    (fun i l => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrFun (congrArg Sigma.fst (val_eq r z j).symm) l),
    PartialMap.ext fun z j => split_enter l p (d.val z j) (s.val z j) (val_eq e z j)⟩

end Joint

end Labels
end Native
end
end WeakUnits.Cells
