module
public import WeakUnits.RecognizedHoms
public import WeakUnits.FinitePreservation

@[expose] public section

/-! # Recognition from component coverage on strict positive diagrams

The hypotheses contain no marking, identity, closure, product,
universal mapping or hom-comparison condition on the source.
-/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}

abbrev Family (U : Tower w S n) (Y : B → Pre (theta n)) :=
  ∀ a, Mor (U.nerve a) (restrict (site n) (Y a))

/-- Surjectivity on components over each lower parallel boundary,
and bijectivity for the last layer, including dimension zero. -/
def Covers : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Prop
  | _,_,_,_,.last _,_,q => Bijective q
  | _,_,_,_,.step _ _ U,_,q => Dense q ∧ Covers U (individual q)

structure Recognized (U : Tower w S n) (q : Family U Y) : Prop where
  recursive : U.Recursive
  marks : Detects q U.marks
  stable : Assembly.stable U.marks q

variable {q : Family U Y}

theorem recognize (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) (s : Covers U q) :
    Recognized U q := by
  induction U with
  | last L =>
    exact ⟨trivial,fun _ i => Fin.elim0 i,ground _ k t s⟩
  | step h A U ih =>
    have j := ih (q := individual q) (hom_complete q k)
      (fun b => (t b.wall).homs (k _) _ _) s.2
    have d := step_detects q k j.stable j.marks
    have z := step_stable q k j.stable j.marks s.1
    have a := Labels.Arrays.layer_of_correct (N := U.system) (h := h)
      (U := Tower.lift h U.marks) j.recursive.products
      (correct q (U := Tower.lift h U.marks) k j.stable z)
      (closed q U.marks k j.marks) (Tower.unit_marks h U)
    exact ⟨⟨j.recursive,a.admits⟩,d,z⟩

theorem Recognized.presents (r : Recognized U q) (k : ∀ a, CompleteSegal (Y a)) :
    Assembly.RealizedFamily U.marks q :=
  Assembly.realizes _ _ r.stable k

theorem realization (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) (s : Covers U q) :
    U.Recursive ∧ ∀ a, ∃ f : Transform (U.real a) (Y a),
      Realization.Pointwise f ∧ (U.label a).seq (arrow (site n) f) = q a := by
  have g := recognize k t s
  refine ⟨g.recursive,fun a => ?_⟩
  obtain ⟨f,e,u,_⟩ := ((g.presents k).1 a).2
  exact ⟨f,e,u⟩

end
end WeakUnits.Cells.Native.Recognition
