module
public import WeakUnits.AllTranslations
public import WeakUnits.IdentityMark

@[expose] public section

/-! # Marking every representative of a unit in the four selected layers -/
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

abbrev onDisk (i : Fin 4) := (U.grids.discrete.obj ((globes 4).upper i)).obj 0

def j₁ {a} (t : U.model.one.X a) : U.onDisk 0 := ⟨_,U.D.edge t⟩
def j₂ {a} (t : U.model.two.X a) : U.onDisk 1 := ⟨_,U.D.plane t⟩
def j₃ {a} (t : U.model.three.X a) : U.onDisk 2 := ⟨_,U.D.cube t⟩
def j₄ {a} (t : U.model.four.X a) : U.onDisk 3 := U.column a t

def marks : Marking (globes 4) U.grids.discrete where
  has := Fin.cases (unitImage U.model.one 0 rfl U.model.rel1 U.j₁)
    (Fin.cases (unitImage U.model.two 1 rfl U.model.rel2 U.j₂)
      (Fin.cases (unitImage U.model.three 2 rfl U.model.rel3 U.j₃)
        (Fin.cases (unitImage U.model.four 3 rfl U.model.equal4 U.j₄) (fun i => Fin.elim0 i))))

theorem marked (c : Outer.Rezk X) : (U.marks.valid X).has U.labelling.plain := by
  intro i
  change Fin 4 at i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact U.cmp₁.tests (U.reg₀ c).binary (U.detects₁ c)
      (j := U.j₁) ((U.labelling.val disk₁).app (m := 0)) (fun _ => rfl)
  · exact U.cmp₂.tests (U.reg₁ c).binary (U.detects₂ c)
      (j := U.j₂) ((U.labelling.val disk₂).app (m := 0)) (fun _ => rfl)
  · exact U.cmp₃.tests (U.reg₂ c).binary (U.detects₃ c)
      (j := U.j₃) ((U.labelling.val disk₃).app (m := 0)) (fun _ => rfl)
  exact U.cmp₄.tests (U.reg₃ c).binary U.detects₄
    (j := U.j₄) ((U.labelling.val disk₄).app (m := 0)) (fun _ => rfl)
end
end Representative
end WeakUnits.Rewriting.Construction
