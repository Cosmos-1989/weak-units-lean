module
public import WeakUnits.StrictDiagramHeight

@[expose] public section

/-! # The domains on an arrow use the source at its input and the target at its output -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource Cells.Plane Cells.Plane.Comparison
variable {J : Category.{0,0}} {R : Indexed.Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}

def raise₁ (R : Indexed.Target J (siteCat 4)) (M : StrictAction (J := J) (fun a => free₁ (E a))) :
    Rise (View.height₁.source M) (View.height₄.source M) :=
  ((stepUp₁ R M (fun _ _ t => nomatch t)).seq
    (stepUp₂ R M (fun _ _ t => nomatch t))).seq
    (stepUp₃ R M (fun _ _ t => nomatch t))

theorem same₁ (M : StrictAction (J := J) (fun a => free₁ (E a)))
    (a b : J.Obj) (P : Part (nerve₁ (free₁ (E b)))) :
    (raise₁ R M).part b P = (height₁ (R.obj a) (E b)).part P := rfl

def raise₂ (R : Indexed.Target J (siteCat 4)) (M : StrictAction (J := J) (fun a => free₂ (G a))) :
    Rise (View.height₂.source M) (View.height₄.source M) :=
  (stepUp₂ R M (fun _ _ t => nomatch t)).seq
    (stepUp₃ R M (fun _ _ t => nomatch t))

theorem same₂ (M : StrictAction (J := J) (fun a => free₂ (G a)))
    (a b : J.Obj) (P : Part (nerve₂ (free₂ (G b)))) :
    (raise₂ R M).part b P = (height₂ (R.obj a) (G b)).part P := rfl

def raise₃ (R : Indexed.Target J (siteCat 4)) (M : StrictAction (J := J) (fun a => free₃ (K a))) :
    Rise (View.height₃.source M) (View.height₄.source M) :=
  stepUp₃ R M (fun _ _ t => nomatch t)

theorem same₃ (M : StrictAction (J := J) (fun a => free₃ (K a)))
    (a b : J.Obj) (P : Part (nerve₃ (free₃ (K b)))) :
    (raise₃ R M).part b P = (height₃ (R.obj a) (K b)).part P := rfl

end
end WeakUnits.Theta.Positive.PureSite.Extension
