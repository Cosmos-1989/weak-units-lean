module
public import Geometry.ModelForProducts
public import WeakUnits.PackingEquivalence

@[expose] public section

/-! # Strict comparison isomorphisms for the individual fibres of the assembled tower -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Disks (globes)
noncomputable section
variable {n : ℕ} {P Q : Space (site n)} {M : Marking (globes n) P} {N : Marking (globes n) Q}
    (U V : ModelFor M)
def identify : object U ≅ object V where
  hom := U.map V (Marking.Hom.unit M)
  inv := V.map U (Marking.Hom.unit M)
  hom_inv_id := (U.map_comp V U _ _).trans U.map_id
  inv_hom_id := (V.map_comp U V _ _).trans V.map_id

variable {B : Type} {C : B → Type} {d e w v : ℕ} {S : Cells.Signature B d w}
    {T : ∀ a, Cells.Signature (C a) e v} {s : ∀ a, C a}
    {X : ∀ a, Tower v (T a) n}

theorem assemble (D : Pack.Data S X s) (b : d+n ≤ w) (c : e+n ≤ v)
    (r : ∀ a, (X a).Recursive) :
    ∃ (R : Pack.Realizes (Pack.system D)) (k : R.obj.Recursive),
      (∀ a i t, (R.obj.marks a).has i t ↔ ((X a).marks (s a)).has i (R.iso.to _ a t)) ∧
      ∀ a, Nonempty ((⟨Shift.model R.obj k b a⟩ : Source n) ≅ ⟨Shift.model (X a) (r a) c (s a)⟩) := by
  obtain ⟨R,m⟩ := Pack.exists_transfer D b c
  exact ⟨R,(Pack.recognized R m r).recursive,Pack.marks R m r,fun a =>
    ⟨identify (Pack.modelFor R a b m r) (ModelFor.fibre (r a) c (s a))⟩⟩

end
end WeakUnits.Geometry.GlobularRows
