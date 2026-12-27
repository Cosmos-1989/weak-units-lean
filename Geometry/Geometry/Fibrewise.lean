module
public import Geometry.RelativeTracks
public import Geometry.ConstantNerves

@[expose] public section

/-! # Strong deformation onto a continuous section over the entire base -/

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

structure Splitting (p : C(A,D)) where
  sectionMap : C(D,A)
  right : ∀ y, p (sectionMap y) = y
  move : C(A,C(I,A))
  start : ∀ x, move x 0 = sectionMap (p x)
  finish : ∀ x, move x 1 = x
  over : ∀ x t, p (move x t) = p x
  fixed : ∀ y t, move (sectionMap y) t = sectionMap y

def deformation {p : Pasting.Map X Y} (c : Contraction p) :
    Pasting.Homotopy (p.thenMap c.sectionMap) (Pasting.identity X) :=
  ⟨c.run,c.natural,c.start,c.finish⟩

def realize_split {p : Pasting.Map X Y} (c : Contraction p) :
    Splitting (realize p).hom where
  sectionMap := (realize c.sectionMap).hom
  right y := by
    obtain ⟨n,s,w,rfl⟩ := simplex_surjective y
    change realize p (realize c.sectionMap _) = _
    rw [atSimplex_map,atSimplex_map,c.right]
  move := Tracks.tracks (deformation c)
  start x := by
    have a := (Tracks.homotopy (deformation c)).apply_zero x
    exact a.trans (ConcreteCategory.congr_hom (realize_comp p c.sectionMap) x)
  finish x := by
    have a := (Tracks.homotopy (deformation c)).apply_one x
    exact a.trans (ConcreteCategory.congr_hom (realize_id X) x)
  over := Tracks.projection (deformation c) p p (fun _ => c.over)
  fixed := Tracks.fixed (deformation c) _ _ (fun _ => c.fixed)

def split {p : Pasting.Map X Y} (h : TrivialFibration p) : Splitting (realize p).hom :=
  realize_split h.contracts.some

namespace Splitting
variable {p : C(A,D)} (s : Splitting p)

def equivalence : ContinuousMap.HomotopyEquiv A D where
  toFun := p
  invFun := s.sectionMap
  left_inv := ⟨⟨⟨fun x => s.move x.2 x.1,by fun_prop⟩,s.start,s.finish⟩⟩
  right_inv := by
    have e : p.comp s.sectionMap = .id _ := ContinuousMap.ext s.right
    rw [e]

def centre (d : D) : p ⁻¹' {d} := ⟨s.sectionMap d,s.right d⟩

def contraction (d : D) :
    ContinuousMap.Homotopy (ContinuousMap.const _ (s.centre d)) (ContinuousMap.id (p ⁻¹' {d})) where
  toFun a := ⟨s.move a.2.val a.1,(s.over a.2.val a.1).trans a.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext ((s.start _).trans (congrArg s.sectionMap x.property))
  map_one_left x := Subtype.ext (s.finish _)

theorem stationary (d : D) (t : I) : s.contraction d (t,s.centre d) = s.centre d :=
  Subtype.ext (s.fixed _ _)

include s in
theorem contractible (d : D) : ContractibleSpace (p ⁻¹' {d}) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨s.centre d,⟨(s.contraction d).symm⟩⟩

end Splitting

end Fibrewise

end
end WeakUnits.Geometry
