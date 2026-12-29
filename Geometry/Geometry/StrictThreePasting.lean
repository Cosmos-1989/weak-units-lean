module
public import Geometry.AdjoiningColimit
public import Geometry.UniversalAmalgamation
public import WeakUnits.StrictThreePasting

@[expose] public section

/-! # Theorem 1.3 for strict three-categories constructed by enrichment -/
namespace WeakUnits.Geometry.Unital.ThreePasting
open CategoryTheory Limits Opposite
open Theta Theta.Site StrictTower.Computad Rewriting.Computad
open Sites.FreeAttachment
noncomputable section
variable {X Y : StrictTower.Computad.Three.Obj} {z w : (theta 4).Obj} {I : Type}

variable {d : GlobeFaces (Support.thetaSystem 4) z w}
    {a : I → Bool → Cell z X} {l : Three.Hom X Y} {t : I → Cell w Y}

/-- Two different colimit statements enter the theorem. The strict category
is obtained by adjoining the generators. The presheaf comparison has
a source obtained by attaching representables along their boundaries. -/
structure Comparison (d : GlobeFaces (Support.thetaSystem 4) z w)
    (a : I → Bool → Cell z X) (l : Three.Hom X Y) (t : I → Cell w Y) : Prop where
  strictColimit : ∃ e, Nonempty (IsColimit
    (Adjoining.cone (d := d) (P := test) (l := l) (t := t) (a := a) e))
  boundary : ∃! v, HasFaces (A := test.nerve X) d a v
  pasting : ∀ v, HasFaces (A := test.nerve X) d a v → Conclusion v (test.map l) t

theorem compare (h : test.ForFaces z w) (f : test.Adjoins d l t a)
    (p : GlobularTest.Pastes (Support.thetaSystem 4) w (test.map l) t) : Comparison d a l t := by
  have g := f.free h
  refine ⟨⟨f.sides,⟨Adjoining.colimit f⟩⟩,unique_faces p g,?_⟩
  intro v k
  have e : v = Sites.FreeAttachment.wall p := face_ext d fun i b => (k i b).trans
    (Sites.FreeAttachment.side p g i b (((Support.thetaSystem 4).proper_iff _).mpr (d.misses b))).symm
  exact e.symm ▸ conclusion p

theorem theorem_1_3 (C : Tower) :
    Comparison faces₁ (fun i e => C.D.vertex (C.a i e)) C.l C.t ∧
    Comparison faces₂ C.b C.m C.s ∧ Comparison faces₃ C.c C.k C.u :=
  ⟨compare first_tests C.paths C.theorem_1_3.1,
    compare second_tests C.plane C.theorem_1_3.2.1,
    compare third_tests C.space C.theorem_1_3.2.2⟩

end
end WeakUnits.Geometry.Unital.ThreePasting
