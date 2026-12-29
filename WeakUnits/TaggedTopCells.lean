module
public import WeakUnits.NewCoordinates
public import WeakUnits.TopPairInclusion

@[expose] public section

/-! # All top cells as pairs of a boundary and a component of its prescribed fibre -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))

abbrev Cells := Σ p : TopPair N, (TopPair.stratum a p).components
abbrev raw := (assigned a).pi.obj (topGlobe (n+1)).obj

def assemble (t : Cells a) : raw a := (TopPair.realize a t.1 t.2).val

theorem assemble_injective : Function.Injective (assemble a) := by
  rintro ⟨p,c⟩ ⟨q,d⟩ h
  have g : (TopPair.realize a p c).val = (TopPair.realize a q d).val := h
  have k : p = q := by
    apply ParallelPair.ext
    intro u
    refine ((assignedLower a).left (p.side u)).symm.trans
      ((congrArg (assignedLower a).inv.app ?_).trans ((assignedLower a).left (q.side u)))
    exact ((TopPair.realize a p c).property u).symm.trans
      ((congrArg ((assigned a).pi.res ((topRim n).face u)) g).trans
      ((TopPair.realize a q d).property u))
  subst q
  exact congrArg (Sigma.mk p) ((TopPair.bijection a p).1 (Subtype.ext g))

theorem assemble_onto (t : raw a) : ∃ c, assemble a c = t := by
  refine Quotient.inductionOn t ?_
  intro u
  let p := TopPair.tag a u
  let c := (TopPair.stratum a p).cls (TopPair.sectionAt a u)
  refine ⟨⟨p,c⟩,(TopPair.class_value a p c).symm.trans ?_⟩
  exact congrArg (TopPair.total a).cls (TopPair.cover a u)

def cells : Entry (raw a) where
  carrier := Cells a
  read := assemble a
  write t := (assemble_onto a t).choose
  restore t := (assemble_onto a t).choose_spec
  back t := assemble_injective a (assemble_onto a (assemble a t)).choose_spec

end
end WeakUnits.Theta.Literal
