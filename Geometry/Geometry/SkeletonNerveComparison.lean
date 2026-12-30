module
public import Geometry.NerveAmalgamation
public import Geometry.InternalCellPasting

@[expose] public section

/-! # The attachment using strict generating and boundary functors on the fourth site -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
open StrictTower.Computad StrictTower.Computad.Boundaries Rewriting.Computad
noncomputable section
variable {z w : (theta 4).Obj} {I : Type} {X Y : Three.Obj}
    (S : test.Shell w) (B : test.Ball w) {d : GlobeFaces (Support.thetaSystem 4) z w}
    {a : I → Bool → Cell z X} {l : Three.Hom X Y} {t : I → Cell w Y}

def Assembles (d : GlobeFaces (Support.thetaSystem 4) z w)
    (a : I → Bool → Cell z X) (l : Three.Hom X Y) (t : I → Cell w Y) : Prop :=
  (∃! m, assigns (X := ⟨X⟩) S d a m) ∧
    ∀ m : I → (rim S ⟶ (⟨X⟩ : StrictCat 3)), assigns S d a m →
      ∃ k, Result (Y := ⟨Y⟩) first_tests S B m l t k

theorem strict_comparison (c : ThreePasting.Comparison d a l t) :
    Assembles S B d a l t := by
  refine ⟨unique_assignment (X := ⟨X⟩) first_tests S d a c.boundary,?_⟩
  intro m r
  obtain ⟨e,⟨u⟩⟩ := c.strictColimit
  have g : test.Adjoins d l t a := Adjoining.adjoins e u
  have k := commutes (Y := ⟨Y⟩) first_tests S d B r g
  have p := c.pasting (family S m) ((face_test S d a m).mpr r)
  exact ⟨k,result (Y := ⟨Y⟩) first_tests S B k
    ⟨colimit (Y := ⟨Y⟩) first_tests S d B r g⟩ p⟩

theorem all_skeleta (C : Tower) :
    Assembles shell₁ ball₁ faces₁ (fun i e => C.D.vertex (C.a i e)) C.l C.t ∧
    Assembles shell₂ ball₂ faces₂ C.b C.m C.s ∧
    Assembles shell₃ ball₃ faces₃ C.c C.k C.u := by
  have p := ThreePasting.theorem_1_3 C
  exact ⟨strict_comparison _ _ p.1,strict_comparison _ _ p.2.1,strict_comparison _ _ p.2.2⟩

end
end WeakUnits.Geometry.Unital.Boundaries
