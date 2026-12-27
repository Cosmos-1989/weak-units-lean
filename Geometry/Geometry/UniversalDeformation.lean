module
public import Geometry.SpacesOfLifts

@[expose] public section

/-! # Stability of realized contractions under arbitrary topological base change -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Fibrewise

variable {A D E : Type*} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace E]

variable {p : C(A,D)}

def pullback (p : C(A,D)) (b : C(E,D)) :=
  {q : E × A // b q.1 = p q.2}

instance (p : C(A,D)) (b : C(E,D)) : TopologicalSpace (pullback p b) :=
  inferInstanceAs (TopologicalSpace {q : E × A // b q.1 = p q.2})

def projection (p : C(A,D)) (b : C(E,D)) : C(pullback p b,E) :=
  ⟨fun q => q.val.1,continuous_fst.comp continuous_subtypeVal⟩

namespace Splitting
variable (s : Splitting p) (b : C(E,D))

def atTime (x : pullback p b) (t : I) : pullback p b :=
  ⟨(x.val.1,s.move x.val.2 t),x.property.trans (s.over _ _).symm⟩

def reindex : Splitting (projection p b) where
  sectionMap := ⟨fun x => ⟨(x,s.sectionMap (b x)),(s.right _).symm⟩,
    (continuous_id.prodMk (s.sectionMap.continuous.comp b.continuous)).subtype_mk _⟩
  right _ := rfl
  move := ContinuousMap.curry ⟨fun a => s.atTime b a.1 a.2,by
    unfold atTime
    exact Continuous.subtype_mk
      (((continuous_fst.comp continuous_subtypeVal).comp continuous_fst).prodMk
        ((s.move.continuous.comp
          ((continuous_snd.comp continuous_subtypeVal).comp continuous_fst)).eval
            continuous_snd)) _⟩
  start x := Subtype.ext (Prod.ext rfl
    ((s.start x.val.2).trans (congrArg s.sectionMap x.property.symm)))
  finish x := Subtype.ext (Prod.ext rfl (s.finish x.val.2))
  over _ _ := rfl
  fixed x t := Subtype.ext (Prod.ext rfl (s.fixed _ t))

end Splitting

/-- A single deformation lies over the given map. It supplies the
strong deformation and contractible fibres for every base change. -/
structure Universal (p : C(A,D)) : Prop where
  deformation : Nonempty (Splitting p)
  fibres : ∀ d, ContractibleSpace (p ⁻¹' {d})
  families : ∀ {E : Type} [TopologicalSpace E] (b : C(E,D)), ContractibleSpace (Lifts p b)
  arbitrary : ∀ {E : Type} [TopologicalSpace E] (b : C(E,D)), Nonempty (Splitting (projection p b))

theorem universal {p : Pasting.Map X Y} (k : TrivialFibration p) :
    Universal (realize p).hom :=
  let s := split k
  ⟨⟨s⟩,s.contractible,fun b => s.lifts_contractible b,fun b => ⟨s.reindex b⟩⟩

end Fibrewise

end
end WeakUnits.Geometry
