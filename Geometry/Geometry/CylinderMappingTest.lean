module
public import Geometry.CylinderLabel

@[expose] public section

/-! # The marked mapping space test for the completed pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

variable (T : Full (theta n))

abbrev strict := diagram (A.valid (read T)).toSimp
abbrev coherent := diagram (A.coherent (read T)).toSimp
abbrev pureSite := diagram (PureSite.marked A (read T)).toSimp
abbrev grid := diagram (Disks.rectDerived A (read T)).toSimp

def project : Mapping (completed A) T ⟶ strict A T :=
  arrow (Realization.test A (label A) (labelled A) (read T))

def derived : strict A T ⟶ coherent A T :=
  arrow (PureSite.includeStrict A (read T))

def forget : coherent A T ⟶ pureSite A T :=
  arrow (PureSite.down A (read T))

def rows : pureSite A T ⟶ grid A T :=
  arrow (PureSite.markedRows A (read T))

def rectangular : strict A T ⟶ grid A T :=
  arrow (Disks.comparison A (read T))

theorem factors : derived A T ≫ forget A T ≫ rows A T = rectangular A T :=
  congrArg arrow (PureSite.factor A (read T))

theorem trivial (k : Complete T) : Small.Trivial (project A T) :=
  (Small.trivial_iff _).mpr (lifting A _ ((complete_iff _).mp k))

theorem project_deformation (k : Complete T) :
    Fibrewise.Universal (SSet.toTop.map (project A T)).hom :=
  Fibrewise.universal (lifting A _ ((complete_iff _).mp k))

theorem via_iso : project A T =
    pre (iso A).inv T ≫ arrow (Realization.project A (read T)) := rfl

theorem before {A : Marking (globes n) P} (h : Marking.Hom A D) :
    pre (send h) T ≫ project A T = project D T ≫ arrow (h.pre (read T)) := by
  rw [via_iso,via_iso,← Category.assoc,← pre_comp]
  have e : (iso A).inv ≫ send h = transform (Realization.send h) ≫ (iso D).inv := by
    rw [Iso.eq_comp_inv,Category.assoc,natural,Iso.inv_hom_id_assoc]
  rw [e,pre_comp,Category.assoc,Category.assoc]
  exact congrArg (fun t => pre (iso D).inv T ≫ arrow t) (Realization.on_source h (read T))

theorem after {U : Full (theta n)} (p : T ⟶ U) :
    post (completed A) p ≫ project A U = project A T ≫ arrow (A.post (readMap p)) := rfl

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
