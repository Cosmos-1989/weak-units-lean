module
public import WeakUnits.LabelledGraph

@[expose] public section

/-! # One planar generator for every labelled filling of a positive path boundary -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}

structure ParallelPaths (X : Pre (theta 4)) where
  side : Bool → (graph X).Globe₁
  nonempty : ∀ e, (side e).total.word ≠ []
  src : (side false).total.src = (side true).total.src
  dst : (side false).total.dst = (side true).total.dst

structure Box (A : Paths X) extends ParallelPaths X where
  image : V X disk₂
  faces : ∀ e, (X.level 0).res (faces₂.face e) image = A.label.app (x := disk₁) (side e)

namespace Paths
variable (A : Paths X)

noncomputable def rules : Rules where
  Edge := V X disk₁
  Box := Box A
  input b := (b.side false).total.word
  output b := (b.side true).total.word
  positive b := b.nonempty false
  coPositive b := b.nonempty true

theorem legal : (graph X).Legal A.rules.sig := by
  intro b
  change Box A at b
  refine ⟨_,_,(b.side false).total.walk,?_⟩
  rw [b.src,b.dst]
  exact (b.side true).total.walk

noncomputable def plane : Computad (emptyThree A.rules) :=
  ⟨graph X,A.legal,fun i => nomatch i⟩

theorem ends (i : Box A) (e : Bool) : A.plane.box_end i e = i.side e := by
  apply Chain.single_ext
  symm
  apply Incidence.Arrow.nonempty_ext (i.nonempty e)
  erw [A.plane.box_words i e]
  cases e <;> rfl

theorem fits : A.plane.second.Fits faces₂ A.label (fun i : Box A => i.image) := by
  constructor
  intro i e
  exact (Box.faces i e).trans (congrArg (A.label.app (x := disk₁)) (A.ends i e).symm)

end Paths

structure Plane (A : Paths X) where
  label : NatMap A.plane.two (X.level 0)
  extension : A.plane.second.Extends A.label (fun i : Box A => i.image) label

noncomputable def withBoxes (A : Paths X) (k : SegalFibrant (Support.thetaSystem 4) X) :
    Plane A :=
  let h := A.plane.second.extend faces₂ k A.fits
  ⟨h.choose,h.choose_spec⟩

namespace Plane
variable {A : Paths X} (B : Plane A)

theorem letter (b : Box A) : B.label.app (x := disk₂) (A.plane.letter₂ b) = b.image :=
  (congrArg (B.label.app (x := disk₂)) (A.plane.box_generator b).symm).trans (B.extension.top b)

theorem covers (p : ParallelPaths X) (u : V X disk₂)
    (h : ∀ e, (X.level 0).res (faces₂.face e) u = A.label.app (x := disk₁) (p.side e)) :
    ∃ i : Box A, (∀ e, A.plane.box_end i e = p.side e) ∧
      B.label.app (x := disk₂) (A.plane.letter₂ i) = u :=
  ⟨⟨p,u,h⟩,A.ends _,B.letter _⟩

end Plane
end WeakUnits.Rewriting.Construction
