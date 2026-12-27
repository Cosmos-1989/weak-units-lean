module
public import Geometry.Fibrewise

@[expose] public section

/-! # Contractible spaces of strict continuous lifts with arbitrary parameters -/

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

variable (E) (p : C(A,D))

def post : C(C(E,A),C(E,D)) := ⟨p.comp,ContinuousMap.continuous_postcomp p⟩

variable {E p}

/-- Strict lifts of a continuous family, with the compact-open topology
on maps and the subspace topology on the fibre. -/
abbrev Lifts (p : C(A,D)) (h : C(E,D)) := post E p ⁻¹' {h}

namespace Splitting
variable (s : Splitting p)

def motion : C(I × A,A) := ⟨fun z => s.move z.2 z.1,by fun_prop⟩

def moveFamily (E : Type*) [TopologicalSpace E] : C(C(E,A),C(I,C(E,A))) :=
  ContinuousMap.curry ⟨fun v =>
    s.motion.comp ((ContinuousMap.const E v.2).prodMk v.1),
    (ContinuousMap.continuous_postcomp s.motion).comp
      (ContinuousMap.continuous_prodMk_const.comp continuous_swap)⟩

/-- Postcomposition preserves the entire deformation onto the section,
including stationarity, without a local compactness assumption on E. -/
def families (E : Type*) [TopologicalSpace E] : Splitting (post E p) where
  sectionMap := post E s.sectionMap
  right h := ContinuousMap.ext fun x => s.right (h x)
  move := s.moveFamily E
  start h := ContinuousMap.ext fun x => s.start (h x)
  finish h := ContinuousMap.ext fun x => s.finish (h x)
  over h t := ContinuousMap.ext fun x => s.over (h x) t
  fixed h t := ContinuousMap.ext fun x => s.fixed (h x) t

include s in
theorem lifts_contractible (h : C(E,D)) : ContractibleSpace (Lifts p h) :=
  (s.families E).contractible h

end Splitting

theorem family_lifting {p : Pasting.Map X Y} (k : TrivialFibration p)
    (h : C(E,space Y)) : ContractibleSpace (Lifts (realize p).hom h) :=
  (split k).lifts_contractible h

end Fibrewise

end
end WeakUnits.Geometry
