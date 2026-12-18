module
public import WeakUnits.NativeRectangle

@[expose] public section

/-! # The canonical hom comparison for every pair of consecutive realized selected diagrams -/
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

variable (lifted : M.Fibres G h p q)
    (w : (u.step (M := M) h).Respects D E)
    (z : ∀ a, Realized (E a) (p a))
    (s : ∀ e, Realized (M.nextMarks G h E e) (q e))

include lifted w z s

theorem correct : Correct D := by
  intro e
  have t := transport w (z e.wall)
  obtain ⟨f,ef,r,_⟩ := t.2
  have l := transport (u.inherit_marks w) (s e)
  obtain ⟨j₀,j⟩ := (Assembly.realized_iff _ _ l.1).mp l
  have k := Outer.DK.criterion f (Realization.complete _) t.1
  have h₁ : Pointwise (u.induced e (p := p) r) :=
    (specified f (u.sends_pin (p := p) r e.src) (u.sends_pin (p := p) r e.tgt)).mp
      (((k.mp ef).2) _ _)
  have a := u.rectangle lifted e r
  have v := (Assembly.succeeds.post
    (show succeeds (down D e) ((u.map e).seq (q e)) from ⟨j₀,j⟩)
    (reading_equiv lifted e).local)
  have cc := t.1.family.hom (a := M.pointAt G h p e.src) (b := M.pointAt G h p e.tgt) rfl
  have j' := (Realization.pointwise_iff (down D e) cc v.choose a).mpr v.choose_spec
  exact fun x => Pasting.HEquiv.cancel_right (h₁ x) (j' x)

end Image
end Native
end
end WeakUnits.Cells
