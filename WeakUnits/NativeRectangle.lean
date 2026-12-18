module
public import WeakUnits.NativeCompatibility

@[expose] public section

/-! # The comparison square on each chosen hom commutes on the original diagrams -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

namespace Image
variable {F : Family S (n+1)} {A : Layer S}
    {N : System A.next (site n)} {M : Mark F A} {G : Grids M.inside} (u : Image N G)
    {x y : (theta n).Obj} {X Y : Shape (theta n)} {l m k : Nat}

open Labels (FamilyOf down Correct inner point)
open Assembly (Realized succeeds)
open Realization (realize insert Pointwise)
open Disks (globes)
open Outer.DK (sends onHomAt specified)
variable {h : d < 4} {D : FamilyOf (n := n+1) (extend h N)}
    {E : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a)}
    {T : B → Pre (theta (n+1))} {Y : A.Ends → Pre (theta n)}
    {p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a))}
    {q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b))}
    {e : A.Ends}

variable (b : M.Fibres G h p q)

def reading (e : A.Ends) : Transform (Y e) ((M.level G h p).Room e) where
  val x := (b.iso e x).to
  natural f t := Subtype.ext ((b.view e).natural f t)

theorem reading_equiv (e : A.Ends) : Pointwise (reading b e) :=
  fun x => Pasting.HEquiv.of_iso (b.iso e x)

variable (e : A.Ends) {f : Transform (realize (D e.wall)) (T e.wall)}
    (r : u.along (p := p) e.wall f)

def induced (r : u.along (p := p) e.wall f) :
    Transform (Labels.realizedRoom D e) ((M.level G h p).Room e) :=
  onHomAt f (u.sends_pin r e.src) (u.sends_pin r e.tgt)

theorem rectangle :
    (insert (down D e)).seq (arrow (site n) ((Labels.inclusion D e).thenMap (u.induced e r))) =
      ((u.map e).seq (q e)).seq (arrow (site n) (reading b e)) := by
  have t := congrArg (fun g => Mor.seq g (arrow (site n) (u.induced e r)))
    (Labels.inclusion_agrees D e)
  refine t.trans ?_
  apply Mor.ext
  intro x j w
  refine Subtype.ext ?_
  have l := congrArg (fun k : Mor ((extend h N).space e.wall)
      (restrict (site (n+1)) (T e.wall)) => (k.val (susp x)).app (m := j)
        (String.bead (N := N) (x := x) (b := e) w)) r
  exact l.trans ((congrArg (((p e.wall).val _).app (m := j)) (u.lift_bead (M := M) h w j)).trans
    (b.agree e (((u.map e).val x).app (m := j) w)).symm)

end Image
end Native
end
end WeakUnits.Cells
