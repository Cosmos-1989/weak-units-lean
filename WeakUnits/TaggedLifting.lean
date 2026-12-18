module
public import WeakUnits.TaggedSpines

@[expose] public section

/-! # Trivial fibrations from object-tagged rows to products of prescribed homs -/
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

open Pasting (PartialMap TrivialFibration val_eq)
open Outer (CompleteSegal)
local notation "K₀" => base (T := T) l

theorem trivial (c : ∀ a, CompleteSegal (T a)) (k : Nat) (x : (theta n).Obj) :
    TrivialFibration ((b.projection l k).val x) := by
  intro K U V u a d r
  let f := (forget (M.choice G h l p)).val (block k x)
  have g : Boundary.Good (K₀) (Support.thetaSystem n).wreathSystem :=
    Boundary.good (Assembly.complete (fun i => c (l i))).fibrant _
  obtain ⟨s,t,e⟩ := g.spinal (block k x) u (a.post f) (d.post (b.toSpine l k x))
    (PartialMap.ext fun z h => (b.square l (a.val z h)).trans
      (congrArg (b.toSpine l k x).app (val_eq r z h)))
  let v : PartialMap V ((D₀ k).obj x) :=
    { val := fun z j => b.enter l (d.val z j) (s.val z j) (val_eq e z j)
      natural := fun w z j => Unital.Change.Labels.ext (s.natural w z j)
        (fun _ _ => congrFun (congrArg Sigma.fst (d.natural w z j)) _) }
  exact ⟨v,PartialMap.ext fun z j => Unital.Change.Labels.ext (val_eq t z j)
    (fun i l => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrFun (congrArg Sigma.fst (val_eq r z j).symm) l),
    PartialMap.ext fun z j => b.split_enter l (d.val z j) (s.val z j) (val_eq e z j)⟩

end Fibres

end Mark
end
end Family
end WeakUnits.Cells
