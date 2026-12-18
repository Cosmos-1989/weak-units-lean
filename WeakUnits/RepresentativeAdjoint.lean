module
public import WeakUnits.MarkedRepresentative
public import WeakUnits.MarkedLiftTrack

@[expose] public section

/-! # The marked adjoint agrees with every chosen cell, before completion -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer.Comparison (unitImage)

abbrev attached := U.marks.realization (Forms.thetaForms 4)
abbrev universal := U.marks.label (Forms.thetaForms 4)

def Extends (p : Transform U.attached X) :=
  U.universal.seq (arrow (site 4) p) = U.labelling

theorem has_adjoint (c : Outer.Rezk X) : ∃ p, U.Extends p :=
  (U.marks.adjoint _ U.labelling (Theta.Disks.tests U.fibrant.injective c.tests)).mpr (U.marked c)

def adjoint (c : Outer.Rezk X) : Transform U.attached X :=
  Classical.choose (U.has_adjoint c)

theorem triangle (c : Outer.Rezk X) : U.Extends (U.adjoint c) :=
  Classical.choose_spec (U.has_adjoint c)

theorem rigid (c : Outer.Rezk X) {p q : Transform U.attached X}
    (h : U.Extends p) (k : U.Extends q) :
    U.marks.Track (Forms.thetaForms 4) p q :=
  Marking.unique (Theta.Disks.tests U.fibrant.injective c.tests) (h.trans k.symm)

theorem realizes_adjoint (c : Outer.Rezk X) :
    U.Realizes (U.universal.seq (arrow (site 4) (U.adjoint c))) := by
  rw [show U.universal.seq (arrow (site 4) (U.adjoint c)) = U.labelling from U.triangle c]
  exact U.realizes_all

theorem marked_adjoint (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) (c : Outer.Rezk X) :
    ∃ (U : Representative X) (p : Transform U.attached X),
      U.Extends p ∧ Coherent U.model ∧ U.HasTranslations ∧
      U.Realizes (U.universal.seq (arrow (site 4) p)) := by
  let U := build f k
  exact ⟨U,U.adjoint c,U.triangle c,U.coherent c,U.hasTranslations c,U.realizes_adjoint c⟩
end
end Representative
end WeakUnits.Rewriting.Construction
