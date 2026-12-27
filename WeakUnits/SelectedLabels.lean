module
public import WeakUnits.NativeRectangle
public import WeakUnits.CanonicalCoverage

@[expose] public section

/-! # Direct change from selected grids to the positive nerve on each fixed pair -/
namespace WeakUnits.Cells.Native.Image
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Family
open Labels (point inner room)
open Realization (Pointwise)
open Outer (CompleteSegal)
open Outer.DK (sends onHomAt specified)
noncomputable section
variable {B : Type} {n d : Nat} {S : Signature B d} {A : Layer S}
    {h : d < 4} {a : B}

abbrev labelling {F : Cells.Family S n} {G : Grids F} {U : Tower 4 S n}
    (u : Image U.system G) {T : B → Pre (theta n)}
    (q : ∀ a, Mor (G.diagrams a) (restrict (site n) (T a))) :
    Recognition.Family U T := fun a => (u.map a).seq (q a)

variable {F : Cells.Family S (n+1)}
    {U : Tower 4 A.next n} {M : Mark F A} {G : Grids M.inside}
    (u : Image U.system G)
    {T : B → Pre (theta (n+1))} {Y : A.Ends → Pre (theta n)}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b))}

theorem point_eq (t : A.X a) :
    M.pointAt G h p t =
    Labels.point (labelling (U := Tower.step h A U) (u.step h) p a) t :=
  congrArg ((p a).val _).app (u.pin (M := M) h t).symm

def adjust (e : A.Ends) : Transform ((M.level G h p).Room e)
    (room e (labelling (U := Tower.step h A U) (u.step h) p e.wall)) :=
  onHomAt (Transform.id (T e.wall)) (u.point_eq p e.src) (u.point_eq p e.tgt)

theorem adjust_equiv (e : A.Ends) : Pointwise (u.adjust p e) :=
  (specified (Transform.id (T e.wall)) (u.point_eq p e.src) (u.point_eq p e.tgt)).mp
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

variable {p} (b : M.Fibres G h p q)

theorem hom_label (e : A.Ends) :
    (labelling u q e).seq (arrow (site n) ((reading b e).thenMap (u.adjust p e))) =
      inner e (labelling (U := Tower.step h A U) (u.step h) p e.wall) := by
  apply Mor.ext
  intro x j w
  exact Subtype.ext ((b.agree e (((u.map e).val x).app (m := j) w)).trans
    (congrArg (((p e.wall).val _).app (m := j)) (u.lift_bead (M := M) h w j).symm))

end
end WeakUnits.Cells.Native.Image
