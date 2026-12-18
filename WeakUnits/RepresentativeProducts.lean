module
public import WeakUnits.RealizedHoms
public import WeakUnits.ActualTranslations
public import WeakUnits.RealizedComposition

@[expose] public section

/-! # Composition on the four levels of realized hom objects -/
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
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

def Products (s : U.RealizedHoms) :=
  U.D.select₀.Products U.D.good₁ (by decide) U.val₀ (i := 0) rfl s.1 ∧
  U.D.select₁.Products U.D.good₂ (by decide) U.val₁ (i := 1) rfl s.2.1 ∧
  U.D.select₂.Products U.D.good₃ (by decide) U.val₂ (i := 2) rfl s.2.2.1 ∧
  U.D.select₃.Products U.D.good₄ (by decide) U.val₃ (i := 3) rfl s.2.2.2

theorem products (s : U.RealizedHoms) : U.Products s :=
  ⟨U.D.select₀.products _ _ _ rfl s.1 U.composes.1,
   U.D.select₁.products _ _ _ rfl s.2.1 U.composes.2.1,
   U.D.select₂.products _ _ _ rfl s.2.2.1 U.composes.2.2.1,
   U.D.select₃.products _ _ _ rfl s.2.2.2 U.composes.2.2.2⟩

def RealUnits :=
  U.cmp₁.RealUnits U.model.rel1 ∧ U.cmp₂.RealUnits U.model.rel2 ∧
  U.cmp₃.RealUnits U.model.rel3 ∧ U.cmp₄.RealUnits U.model.equal4

include c in
theorem real_units : U.RealUnits :=
  ⟨U.cmp₁.real_units (good U.fibrant (site 4)) (U.detects₁ c),
   U.cmp₂.real_units (good U.fibrant (site 4)).next (U.detects₂ c),
   U.cmp₃.real_units (good U.fibrant (site 4)).next.next (U.detects₃ c),
   U.cmp₄.real_units (good U.fibrant (site 4)).next.next.next U.detects₄⟩

def Unital :=
  U.cmp₁.Unital ∧ U.cmp₂.Unital ∧ U.cmp₃.Unital ∧ U.cmp₄.Unital

theorem unital (b : U.RealUnits) (k : U.CompleteHoms) : U.Unital :=
  ⟨U.cmp₁.unital b.1 (fun _ x y => (k.1 _ x y).fibrant.injective),
   U.cmp₂.unital b.2.1 (fun _ x y => (k.2.1 _ x y).fibrant.injective),
   U.cmp₃.unital b.2.2.1 (fun _ x y => (k.2.2.1 _ x y).fibrant.injective),
   U.cmp₄.unital b.2.2.2 (fun _ x y => (k.2.2.2 _ x y).fibrant.injective)⟩

def Paired := U.cmp₂.Paired ∧ U.cmp₃.Paired ∧ U.cmp₄.Paired

theorem paired (b : U.RealUnits) (k : Coherent U.model) : U.Paired :=
  ⟨U.cmp₂.paired b.2.1 k.inTwo,U.cmp₃.paired b.2.2.1 k.inThree,
   U.cmp₄.paired b.2.2.2 k.inFour⟩
end
end Representative
end WeakUnits.Rewriting.Construction
