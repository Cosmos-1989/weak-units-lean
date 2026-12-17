module
public import WeakUnits.FirstCollapse
public import WeakUnits.LabelSpace
public import WeakUnits.PastingTheorem

@[expose] public section

/-! # All globe degeneracies and the mapping theorem with the concrete completeness tests -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Strings Collapse.Wreath Positive
namespace Disks

theorem exhaustive (n) (x : (theta n).Obj) (h : (Support.thetaSystem n).globe x) :
    x = (theta n).pt ∨ ∃ i, x = (pair n i).high := by
  induction n with
  | zero => exact .inl (Subsingleton.elim (α := Unit) x ())
  | succ n ih =>
    rcases globe_cases x h with e|⟨y,g,rfl⟩
    · exact .inl e
    apply Or.inr
    rcases ih y g with rfl|⟨i,rfl⟩
    · exact ⟨0,rfl⟩
    exact ⟨i.succ,rfl⟩

theorem active (n) (i : Fin n) : (Support.thetaSystem n).active (pair n i).down := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact terminal (n+1) (start n).down
    exact ⟨⟨rfl,rfl⟩,fun _ _ _ => ih j⟩

noncomputable def globes (n) : Collapses (theta n) :=
  ⟨Fin n,fun i => (pair n i).high,fun i => (pair n i).low,fun i => (pair n i).down⟩

variable {T : Pre (theta n)}

def Complete (T : Pre (theta n)) : Prop :=
  ∀ i : Fin n, let d := T.act (pair n i).down
    Vertical.Anodyne (Pasting.inside d.range d.saturation)

noncomputable def tests (f : InjectiveFibrant T) (c : Complete T) : Marks.Tests (globes n) T where
  kan _ := object_kan f _
  complete i :=
    { back := T.act ((pair n i).faces.face false)
      retract := by
        intro m t
        exact (T.comp _ _ t).trans
          ((congrArg (fun g => (T.act g).app t) ((pair n i).split false)).trans (T.ident t))
      test := c i }

theorem marked_mapping (P : Space (site n)) (A : Marking (globes n) P)
    (f : SegalFibrant (Support.thetaSystem n) T) (c : Complete T) :
    Pasting.TrivialFibration (A.select (Forms.thetaForms n) T) ∧
    Nonempty (Pasting.Contraction (A.select (Forms.thetaForms n) T)) :=
  ⟨A.lifting _ (tests f.injective c),A.contraction _ (tests f.injective c)⟩

end Disks
end WeakUnits.Theta
