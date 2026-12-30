module
public import WeakUnits.PackingRecursive
public import WeakUnits.RowModelBinary

@[expose] public section

/-! # Each marked positive nerve and its realization survive the insertion of new directions -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
open Recognition (Family Covers Recognized recognize)
open Labels.Joint (individual)
variable {V : ∀ a, Tower v (T a) n} {D : Data S V s} (R : Realizes (system D))
variable (tr : Transfers R) (r : ∀ a, (V a).Recursive) (a : B)

def into (tr : Transfers R) (r : ∀ a, (V a).Recursive) :
    Marking.Hom (R.obj.marks a) ((V a).marks (s a)) where
  map := R.iso.forward a
  keep i t := (marks R tr r a i t).mp

def back (tr : Transfers R) (r : ∀ a, (V a).Recursive) :
    Marking.Hom ((V a).marks (s a)) (R.obj.marks a) where
  map := R.iso.reverse a
  keep i t u := (marks R tr r a i _).mpr
    ((congrArg (((V a).marks (s a)).has i) (R.iso.right _ a t)).mpr u)

include tr r in
theorem into_back :
    (into R a tr r).seq (back R a tr r) = Marking.Hom.unit (R.obj.marks a) :=
  Marking.Hom.ext (R.iso.forward_reverse a)

include tr r in
theorem back_into :
    (back R a tr r).seq (into R a tr r) = Marking.Hom.unit ((V a).marks (s a)) :=
  Marking.Hom.ext (R.iso.reverse_forward a)

def modelFor (b : d+n ≤ w) (tr : Transfers R) (r : ∀ a, (V a).Recursive) :
    ModelFor ((V a).marks (s a)) :=
  ModelFor.change (ModelFor.fibre (recognized R tr r).recursive b a)
    (into R a tr r) (back R a tr r) (into_back R tr r a) (back_into R tr r a)

theorem assembled (D : Data S V s) (b : d+n ≤ w) (c : e+n ≤ v) (r : ∀ a, (V a).Recursive) :
    ∃ R : Realizes (system D), R.obj.Recursive ∧
      ∀ a i t, (R.obj.marks a).has i t ↔ ((V a).marks (s a)).has i (R.iso.to _ a t) := by
  obtain ⟨R,m⟩ := exists_transfer D b c
  exact ⟨R,(recognized R m r).recursive,marks R m r⟩

end
end WeakUnits.Cells.Native.Pack
