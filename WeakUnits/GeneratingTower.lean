module
public import WeakUnits.LabelledCubes

@[expose] public section

/-! # Building the labelled free computad from an arbitrary fibrant Segal target -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}

variable {A : Paths X} {B : Plane A}

structure Space (B : Plane A) where
  label : NatMap B.space.three (X.level 0)
  extension : B.space.third.Extends B.label (fun j : Filler B => j.image) label

noncomputable def withCubes (B : Plane A) (k : SegalFibrant (Support.thetaSystem 4) X) :
    Space B :=
  let h := B.space.third.extend faces₃ k B.fits
  ⟨h.choose,h.choose_spec⟩

namespace Space
variable (D : Space B)

theorem letter (j : Filler B) : D.label.app (x := disk₃) (B.space.letter₃ j) = j.image :=
  (congrArg (D.label.app (x := disk₃)) (B.space.cube_generator j).symm).trans (D.extension.top j)

noncomputable def labelling : Transform B.space.nerve₃.const (X.pull (Reduction.top 3).i) :=
  B.space.downstairs D.label

theorem recovers : (Reduction.top 3).extend D.labelling = D.label.fromVertices :=
  (Reduction.top 3).extend_restrict (F := B.space.nerve₃.const) D.label.fromVertices

theorem generates (p : ParallelDiagrams A) (u : V X disk₃)
    (h : ∀ e, (X.level 0).res (faces₃.face e) u = B.label.app (x := disk₂) (p.side e)) :
    ∃ i : Filler B, (∀ e, B.space.cube_end i e = p.side e) ∧
      (D.labelling.val (topGlobe 3).obj).app (m := 0) (B.space.letter₃ i) = u :=
  ⟨⟨p,u,h⟩,B.ends _,(B.space.on_disks _ _).trans (D.letter _)⟩

theorem image₂ {x} (t : B.space.two.obj x) :
    D.label.app (B.space.third.inc.app t) = B.label.app t :=
  congrArg (fun f : NatMap B.space.two (X.level 0) => f.app t) D.extension.lower

theorem image₁ {x} (t : B.space.one.obj x) :
    D.label.app (B.space.third.inc.app (B.space.second.inc.app t)) = A.label.app t :=
  (D.image₂ _).trans (congrArg (fun f : NatMap B.space.one (X.level 0) =>
    f.app t) B.extension.lower)

theorem image₀ (t : V X disk₀) :
    D.label.app (x := disk₀) (B.space.third.inc.app
      (B.space.second.inc.app (B.space.first.inc.app (x := disk₀) t))) = t :=
  (D.image₁ _).trans (A.start t)

end Space

structure Tower (X : Pre (theta 4)) where
  edges : Paths X
  boxes : Plane edges
  cubes : Space boxes

noncomputable def generate (k : SegalFibrant (Support.thetaSystem 4) X) : Tower X :=
  ⟨paths k,withBoxes _ k,withCubes _ k⟩

namespace Tower
variable (R : Tower X)

noncomputable abbrev base := R.boxes.space
noncomputable abbrev map := R.cubes.labelling
noncomputable abbrev span := assigned R.map
noncomputable abbrev nerve := R.span.pi
noncomputable def lower : SetIso R.base.nerve₃ (R.nerve.pull (Reduction.top 3).i) :=
  assignedLower R.map

theorem conclusion (f : SegalFibrant (Support.thetaSystem 4) X) (k : (topRim 3).ZeroFibres X) :
    AssignedConclusion R.map := R.base.fixedBoundary _ f k

noncomputable def category (f : SegalFibrant (Support.thetaSystem 4) X) (k : (topRim 3).ZeroFibres X) :
    PresentationByCategory R.nerve :=
  R.base.four _ f k

/-- No other generators enter the top dimension. -/
theorem fibres (p : TopPair R.base.nerve₃) :
    Function.Injective (TopPair.realize R.map p) ∧
    ∀ t : TopPair.Cells R.nerve R.lower p, ∃ c, TopPair.realize R.map p c = t :=
  TopPair.bijection _ _

end Tower
end WeakUnits.Rewriting.Construction
