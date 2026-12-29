module
public import WeakUnits.DiagramSlices
public import WeakUnits.HeightSubdomains
public import WeakUnits.IndexedProjections

@[expose] public section

/-! # Restriction and extension of subdiagrams along the three nerve inclusions -/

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

variable {A : J.Obj → Four.{0}} (R : Indexed.Target J (siteCat 4))
    (M : StrictAction (J := J) A)

def stepUp₁ (h : ∀ a c, (A a).two.X c → False) :
    Rise (View.height₁.source M) (View.height₂.source M) :=
  advance (fun a => slice₁ (A a)) (fun _ => emptyEnd _) (fun _ => emptyEnd _)
    (fun a => empty₂ (h a)) (fun f _ t => Levels.comm₁ (M.res f) t) R.at₂

def stepUp₂ (h : ∀ a c, (A a).three.X c → False) :
    Rise (View.height₂.source M) (View.height₃.source M) :=
  advance (fun a => slice₂ (A a)) (fun _ => emptyEnd _) (fun _ => emptyEnd _)
    (fun a => empty₃ (h a)) (fun f _ t => Levels.comm₂ (M.res f) t) R.at₃

def stepUp₃ (h : ∀ a c, (A a).four.X c → False) :
    Rise (View.height₃.source M) (View.height₄.source M) :=
  advance (fun a => slice₃ (A a)) (fun _ => emptyEnd _) (fun _ => emptyEnd _)
    (fun a => empty₄ (h a)) (fun f _ t => Levels.comm₃ (M.res f) t) R

end
end WeakUnits.Theta.Positive.PureSite.Extension
