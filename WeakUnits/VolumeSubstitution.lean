module
public import WeakUnits.SelectedSubstitution

@[expose] public section

/-! # Parallel boundaries and maps of spatial pasting diagrams -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

namespace Map₂
variable (m : Map₂ C D) {p q : C.Globe₂}

theorem parallel (h : p.principal.val.Selected)
    (a : p.principal.val.src = q.principal.val.src)
    (b : p.principal.val.dst = q.principal.val.dst) :
    (m.grid p).principal.val.src = (m.grid q).principal.val.src ∧
    (m.grid p).principal.val.dst = (m.grid q).principal.val.dst := by
  have eq (e : Bool) : C.edge₂ p e = C.edge₂ q e := by
    apply Chain.single_ext
    apply Incidence.Arrow.nonempty_ext
    · rw [C.edge₂_word]
      cases e
      · exact h.positive.1
      exact h.positive.2
    rw [C.edge₂_word,C.edge₂_word,a,b]
  have k (e : Bool) := congrArg (fun z : D.graph.Globe₁ => z.total.word)
    ((m.edge₂ p e).trans ((congrArg m.word (eq e)).trans (m.edge₂ q e).symm))
  simp only [D.edge₂_word] at k
  exact ⟨k false,k true⟩

end Map₂

structure Map₃ (C : Computad Z) (D : Computad Z') extends Map₂ C D where
  cube : Z.shape.Box → Z'.shape.Box
  volume : NatMap C.nerve₃ D.nerve₃
  cubes : C.spaceStep.Subst D.spaceStep (panel.pull (Reduction.top 2).r) cube volume

namespace Map₃
variable (m : Map₃ C D)

def three : NatMap C.three D.three := m.volume.pull (Reduction.top 3).r

theorem third : C.third.Subst D.third m.two m.cube m.three := m.cubes.raise

theorem pulls : Pulls m.volume :=
  C.spaceGeometry.pulls D.spaceGeometry m.cubes (Pulls.up m.toMap₂.pulls)

def block (p : C.Globe₃) : D.Globe₃ := m.three.app (x := disk₃) p

theorem generator (i : Z.shape.Box) : m.block (C.letter₃ i) = D.letter₃ (m.cube i) :=
  (congrArg m.block (C.cube_generator i).symm).trans
    ((m.third.top _).trans (D.cube_generator _))

def ofCubes (k : Map₂ C D) (e : Z.shape.Box → Z'.shape.Box)
    (a : ∀ i t, k.grid (C.cube_end i t) = D.cube_end (e i) t) : Map₃ C D :=
  let g := (C.spaceStep.free D.spaceGeometry.strict).raise
  let q := substitute (s := C.third) (s' := D.third) g k.two e (d := faces₃) a
  ⟨k,e,_,Subst.down q.choose_spec⟩
end Map₃
end
end WeakUnits.Rewriting.Computad
