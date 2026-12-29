module
public import WeakUnits.StrictThreeBoundaries

@[expose] public section

/-! # The three strict adjoining problems, including existence of each next skeleton -/
namespace WeakUnits.StrictTower.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting.Computad Rewriting.Computad.HorizontalScreen
noncomputable section
variable {O E I J : Type}
variable {L H T : Three.Obj} {D : Points O}

variable {x y : (theta 4).Obj} {d : GlobeFaces (Support.thetaSystem 4) x y}
    {a : E → Bool → O} {b : I → Bool → Cell disk₁ L}
    {l : Three.Hom D.obj L} {m : Three.Hom L H} {t : E → Cell disk₁ L} {s : I → Cell disk₂ H}

theorem extend (h : test.ForFaces x y) {u : I → Bool → Cell x L}
    (k : GlobularTest.Attaches (L := test.nerve L) d u) :
    ∃ H, ∃ m : Three.Hom L H, ∃ s : I → Cell y H, test.Adjoins d m s u := by
  obtain ⟨K,j,t,f⟩ := k.1
  obtain ⟨H,m,e,_,g⟩ := h.realize f
  exact ⟨H,m,fun i => e.to.app (t i),g⟩

theorem first (D : Points O) (a : E → Bool → O) :
    ∃ L, ∃ l : Three.Hom D.obj L, ∃ t : E → Cell disk₁ L, D.Creates l t a := by
  obtain ⟨K,j,t,f⟩ := (Rewriting.IntrinsicTower.tower.first O E a).1
  obtain ⟨L,l,e,_,g⟩ := first_tests.realize (ChangeModel.domain D.chart.symm f)
  exact ⟨L,l,fun i => e.to.app (t i),g⟩

theorem second_attach (f : D.Creates l t a) (k : Positive D l b) :
    GlobularTest.Attaches (L := test.nerve L) faces₂ b :=
  Rewriting.IntrinsicTower.tower.second (D.creates_iff.mp f) I b ((positive_iff D l b).mp k)

theorem second (f : D.Creates l t a) (k : Positive D l b) :
    ∃ H, ∃ m : Three.Hom L H, ∃ s : I → Cell disk₂ H, test.Adjoins faces₂ m s b :=
  extend second_tests (second_attach f k)

theorem third_attach (f : D.Creates l t a) (k : Positive D l b) (g : test.Adjoins faces₂ m s b)
    {c : J → Bool → Cell disk₂ H} (v : Admissible D l m c) :
    GlobularTest.Attaches (L := test.nerve H) faces₃ c :=
  Rewriting.IntrinsicTower.tower.third (D.creates_iff.mp f) ((positive_iff D l b).mp k)
    (g.free second_tests) J c ((admissible_iff D l m c).mp v)

theorem third (f : D.Creates l t a) (k : Positive D l b) (g : test.Adjoins faces₂ m s b)
    {c : J → Bool → Cell disk₂ H} (v : Admissible D l m c) :
    ∃ T, ∃ j : Three.Hom H T, ∃ q : J → Cell disk₃ T, test.Adjoins faces₃ j q c :=
  extend third_tests (third_attach f k g v)

end
end WeakUnits.StrictTower.Computad
