module
public import WeakUnits.AdjoiningTransport
public import WeakUnits.FreeTower

@[expose] public section

/-! # The strict three-category tests for the first three globes -/
namespace WeakUnits.StrictTower.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting.Computad Rewriting.Computad.HorizontalScreen
noncomputable section
variable {O E I J : Type}

abbrev Three := strict 3
abbrev test := (shapes 3).raised
abbrev Cell (x : (theta 4).Obj) (A : Three.Obj) := Three.Hom (test.shape x) A

theorem first_tests : test.ForFaces disk₀ disk₁ :=
  (density 3).raised_faces (theta 3).pt ((Reduction.top 2).i.obj
    ((Reduction.top 1).i.obj (topGlobe 1).obj))

theorem second_tests : test.ForFaces disk₁ disk₂ :=
  (density 3).raised_faces ((Reduction.top 2).i.obj
    ((Reduction.top 1).i.obj (topGlobe 1).obj)) ((Reduction.top 2).i.obj (topGlobe 2).obj)

theorem third_tests : test.ForFaces disk₂ disk₃ :=
  (density 3).raised_faces ((Reduction.top 2).i.obj (topGlobe 2).obj) (topGlobe 3).obj

/-- The discrete category on a prescribed set, represented on all four levels. -/
structure Points (O : Type) where
  obj : Three.Obj
  chart : SetIso (discrete (theta 4) O) (test.nerve obj)

def points (O : Type) : Points O :=
  let k := (density 3).presents (discrete (theta 3) O) (fun x => Strings.theta_constant 3 x O)
  ⟨k.choose,(Classical.choice k.choose_spec).pull (Reduction.top 3).r⟩

namespace Points
variable (D : Points O) {L : Three.Obj}

def vertex (a : O) : Cell disk₀ D.obj := D.chart.to.app a

def start (l : Three.Hom D.obj L) : NatMap (discrete (theta 4) O) (test.nerve L) :=
  D.chart.to.seq (test.map l)

def Creates (l : Three.Hom D.obj L) (t : E → Cell disk₁ L) (a : E → Bool → O) :=
  test.Adjoins faces₁ l t (fun i b => D.vertex (a i b))

theorem creates_iff {l : Three.Hom D.obj L} {t : E → Cell disk₁ L} {a : E → Bool → O} :
    D.Creates l t a ↔ GlobularTest.Free faces₁ (D.start l) t a := by
  constructor
  · intro k
    have e := ChangeModel.domain D.chart (Tests.Adjoins.free k first_tests)
    have m : (fun i u => D.chart.inv.app (D.vertex (a i u))) = a :=
      funext fun i => funext fun _ => D.chart.left _
    rw [m] at e
    exact e
  intro k
  have e := ChangeModel.domain D.chart.symm k
  have m : D.chart.symm.to.seq (D.start l) = test.map l :=
    NatMap.ext fun s => congrArg (test.map l).app (D.chart.right s)
  rw [m] at e
  exact Tests.adjoins_of_free first_tests e

end Points

end
end WeakUnits.StrictTower.Computad
