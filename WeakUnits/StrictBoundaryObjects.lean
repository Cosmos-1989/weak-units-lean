module
public import WeakUnits.ShellEquations

@[expose] public section

/-! # All four strict globe boundaries used in the three attachments -/
namespace WeakUnits.StrictTower.Computad.Boundaries
open Theta Theta.Site Theta.Collapse Rewriting.Computad
noncomputable section

abbrev point := (theta 3).pt
abbrev line := (Reduction.top 2).i.obj ((Reduction.top 1).i.obj (topGlobe 1).obj)
abbrev plane := (Reduction.top 2).i.obj (topGlobe 2).obj
abbrev solid := (topGlobe 3).obj

def ball₀ : test.Ball disk₀ := Tests.raisedBall point
def ball₁ : test.Ball disk₁ := Tests.raisedBall line
def ball₂ : test.Ball disk₂ := Tests.raisedBall plane
def ball₃ : test.Ball disk₃ := Tests.raisedBall solid

def shell₀ : test.Shell disk₀ := Tests.raisedShell (n := 3) (z := point) faces₁
def shell₁ : test.Shell disk₁ := Tests.raisedShell (n := 3) (z := line) faces₂
def shell₂ : test.Shell disk₂ := Tests.raisedShell (n := 3) (z := plane) faces₃
def shell₃ : test.Shell disk₃ := Tests.raisedShell (n := 3) (z := solid) (GlobeFaces.highest 3)

theorem vertices (X : Three.Obj) :
    ∃ f : Three.Hom shell₀.obj X, ∀ g, g = f :=
  Tests.Shell.initial first_tests shell₀ X

end
end WeakUnits.StrictTower.Computad.Boundaries
