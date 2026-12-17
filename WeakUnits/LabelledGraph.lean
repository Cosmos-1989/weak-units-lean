module
public import WeakUnits.ActualGenerators

@[expose] public section

/-! # Taking all objects and edges of a Segal target -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}

abbrev V (X : Pre (theta 4)) (z) := (X.level 0).obj z

noncomputable def graph (X : Pre (theta 4)) : Incidence (V X disk₁) where
  Obj := V X disk₀
  src := (X.level 0).res (faces₁.face false)
  dst := (X.level 0).res (faces₁.face true)

def emptySignature (E : Type) : Signature E :=
  ⟨Empty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩

def emptyThree (P : Rules) : Three P where
  shape := emptySignature P.Edge
  side _ := ⟨(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩
  full _ := (fun i => nomatch i)

def graphOnly (G : Incidence E) : Computad (emptyThree (emptySignature E).rules) :=
  ⟨G,(fun i => nomatch i),(fun i => nomatch i)⟩

noncomputable abbrev source₁ (X : Pre (theta 4)) := graphOnly (graph X)

noncomputable def objects (X : Pre (theta 4)) : NatMap (source₁ X).zero (X.level 0) :=
  discretePoints (K := X.level 0) id

theorem object_image (a : V X disk₀) : (objects X).app (x := disk₀) a = a :=
  discretePoints_at (K := X.level 0) id a

theorem fits_edges (X : Pre (theta 4)) :
    (source₁ X).first.Fits faces₁ (objects X) id := by
  constructor
  intro i e
  erw [edge_ends,object_image (X := X)]
  cases e <;> rfl

structure Paths (X : Pre (theta 4)) where
  label : NatMap (source₁ X).one (X.level 0)
  extension : (source₁ X).first.Extends (objects X) id label

noncomputable def paths (k : SegalFibrant (Support.thetaSystem 4) X) : Paths X :=
  let h := (source₁ X).first.extend faces₁ k (fits_edges X)
  ⟨h.choose,h.choose_spec⟩

namespace Paths
variable (A : Paths X)

theorem letter (i : V X disk₁) : A.label.app (x := disk₁) ((graph X).letter₁ i) = i := by
  have h := A.extension.top i
  rw [edge_generator] at h
  exact h

theorem start (v : V X disk₀) :
    A.label.app (x := disk₀) ((source₁ X).first.inc.app (x := disk₀) v) = v :=
  (congrArg (fun f : NatMap (source₁ X).zero (X.level 0) => NatMap.app f (x := disk₀) v) A.extension.lower).trans (object_image (X := X) v)

theorem covers (a b : V X disk₀) (t : V X disk₁)
    (u : (X.level 0).res (faces₁.face false) t = a)
    (v : (X.level 0).res (faces₁.face true) t = b) :
    ∃ p : (graph X).Globe₁, p.total.word ≠ [] ∧ p.total.src = a ∧ p.total.dst = b ∧
      A.label.app (x := disk₁) p = t := by
  refine ⟨(graph X).letter₁ t,?_,?_,?_,A.letter t⟩ <;> rw [Incidence.letter₁_val]
  · exact List.cons_ne_nil _ _
  · exact u
  exact v

end Paths
end WeakUnits.Rewriting.Construction
