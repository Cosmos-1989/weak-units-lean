module
public import WeakUnits.NerveLevels

@[expose] public section

/-! # Adding the empty last coordinate commutes with every strict map -/
namespace WeakUnits.Cells.Native.Levels
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Collapse
open Diagram FreeSource Plane Plane.Comparison
noncomputable section
variable {A B C : Four.{0}} {n : Nat} {R : Pre (siteCat 4)}

def step₀ (A : Four.{0}) : Moving (Reduction.top 0).i (FaceMap.ident _) (zero A) (first A) :=
  Moving.pin (A := objects A.O) (by decide) (constant A.one (site 0))

def step₁ (A : Four.{0}) : Moving (Reduction.top 1).i (FaceMap.ident _) (first A) (second A) :=
  (Moving.pin (A := A.one) (by decide) (constant A.two (site 0))).step
    (p := Step.ident (objects A.O)) (by decide)

def step₂ (A : Four.{0}) : Moving (Reduction.top 2).i (FaceMap.ident _) (second A) (AtThree.all A) :=
  ((Moving.pin (A := A.two) (by decide) (AtThree.last A)).step
    (p := Step.ident A.one) (by decide)).step (p := Step.ident (objects A.O)) (by decide)

abbrev step₃ (A : Four.{0}) := AtThree.include₀ A

abbrev up (x : Augmented.Shape (region n)) : (siteCat (n+1)).Obj :=
  some ((Lower.included n).obj x)

variable (f : StrictMap A B)

abbrev inc₀ (A : Four.{0}) {x : Augmented.Shape (region 0)} (s : (nerve₀ A).obj (some x)) :
    (nerve₁ A).obj (up x) := ((step₀ A).atShape x.val).val PUnit.unit s

theorem comm₀ {x : Augmented.Shape (region 0)} (s : (nerve₀ A).obj (some x)) :
    (on₁ f).app (inc₀ A s) = inc₀ B ((on₀ f).app s) := by
  exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

abbrev inc₁ (A : Four.{0}) {x : Augmented.Shape (region 1)} (s : (nerve₁ A).obj (some x)) :
    (nerve₂ A).obj (up x) := ((step₁ A).atShape x.val).val PUnit.unit s

theorem comm₁ {x : Augmented.Shape (region 1)} (s : (nerve₁ A).obj (some x)) :
    (on₂ f).app (inc₁ A s) = inc₁ B ((on₁ f).app s) := by
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j0
  apply heq_of_eq
  exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

abbrev inc₂ (A : Four.{0}) {x : Augmented.Shape (region 2)} (s : (nerve₂ A).obj (some x)) :
    (nerve₃ A).obj (up x) := ((step₂ A).atShape x.val).val PUnit.unit s

theorem comm₂ {x : Augmented.Shape (region 2)} (s : (nerve₂ A).obj (some x)) :
    (on₃ f).app (inc₂ A s) = inc₂ B ((on₂ f).app s) := by
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j0
  apply heq_of_eq
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j1
  apply heq_of_eq
  exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

abbrev inc₃ (A : Four.{0}) {x : Augmented.Shape (region 3)} (s : (nerve₃ A).obj (some x)) :
    (nerve₄ A).obj (up x) := ((step₃ A).atShape x.val).val PUnit.unit s

theorem comm₃ {x : Augmented.Shape (region 3)} (s : (nerve₃ A).obj (some x)) :
    (on₄ f).app (inc₃ A s) = inc₃ B ((on₃ f).app s) := by
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j0
  apply heq_of_eq
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j1
  apply heq_of_eq
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro j2
  apply heq_of_eq
  exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

end
end WeakUnits.Cells.Native.Levels
