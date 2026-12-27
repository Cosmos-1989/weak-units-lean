module
public import WeakUnits.ComparisonSquares

@[expose] public section

/-! # Characterizing unit preservation by existence of a compatible map of targets -/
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

namespace Rectangular
open Rect (rho)
open PositiveFamily (LabelsAt Test)

variable {C : Type} {S' : Signature C d w} {V : Tower w S' n} {Z : C → Pre (theta n)}
    {f : FaceMap S S'} {q : Family U Y} {p : Family V Z}
    {u : Label U Y} {v : Label V Z}
    {m : Tower.Strict f U V} {g : ∀ a, Transform (Y a) (Z (f.map a))}

variable {j : ∀ a, Transform (U.real a) (Y a)}
    {b : ∀ a, Transform (V.real a) (Z a)}
    (r : Induces u j) (s : Induces v b) (l : ∀ a, CompleteSegal (Z a))

variable (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (w' : ∀ a, Top (Z a)) (p₀ : Covered u) (p₁ : Covered v)

include r s l

theorem realize_square (c : m.Marked) (e : ∀ a, Realization.Pointwise (j a)) :
    ∃ g : ∀ a, Transform (Y a) (Z (f.map a)), Square m g u v := by
  have x (a) := ((e a).local _ (l (f.map a))).onto
    ((Tower.Strict.Marked.action c a).thenMap (b (f.map a))).plain
  refine ⟨fun a => Transform.forget (x a).choose,(natural_iff r s l c).mpr ?_⟩
  intro a
  have w := (x a).choose_spec
  rw [← Transform.plain_forget (x a).choose] at w
  exact w

theorem unique_square (c : m.Marked) (e : ∀ a, Realization.Pointwise (j a))
    {g' : ∀ a, Transform (Y a) (Z (f.map a))}
    (x : Square m g u v) (y : Square m g' u v) (a) :
    ((Y a).maps (Z (f.map a))).cls (g a).plain =
    ((Y a).maps (Z (f.map a))).cls (g' a).plain :=
  ((e a).local _ (l _)).one ((Square.natural l x c r s a).trans (Square.natural l y c r s a).symm)

omit r s in
include k t w' p₀ p₁ in
theorem preserves_iff :
    m.Preserves (recognition k t p₀).1 (recognition l w' p₁).1 ↔
    ∃ g : ∀ a, Transform (Y a) (Z (f.map a)), Square m g u v := by
  constructor
  · intro e
    obtain ⟨d,j,h,r⟩ := recognition k t p₀
    obtain ⟨a,b,_,s⟩ := recognition l w' p₁
    exact realize_square r s l ((Tower.Strict.preserves_iff d a m).mp e) h
  rintro ⟨g,e⟩
  exact Square.preserves l e k t w' p₀ p₁

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
