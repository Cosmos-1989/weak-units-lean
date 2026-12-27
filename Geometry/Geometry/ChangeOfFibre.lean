module
public import Geometry.AmbientCategories
public import Geometry.IntrinsicBases

@[expose] public section

/-! # Reindexing the active category and its punctured subcategory in either dimension -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}


variable {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]

theorem RealizesEquivalence.source {g : D ⥤ B} (h : RealizesEquivalence g) (e : IsoCat A D) :
    RealizesEquivalence (e.functor ⋙ g) := by
  obtain ⟨w,r⟩ := h
  refine ⟨(classifyingIso e).toHomotopyEquiv.trans w,?_⟩
  have k : CategoryTheory.nerveMap (e.functor ⋙ g) =
      (nerveOfIso e).hom ≫ CategoryTheory.nerveMap g := rfl
  unfold realizeFunctor
  rw [k,CategoryTheory.Functor.map_comp]
  change w.toFun.comp (classifyingIso e).toContinuousMap = _
  rw [r]
  rfl

open Theta (Fibre FibreChange theta)
open Theta.Site (SetPre)
open Theta.Collapse (topGlobe)
open Labelled
variable {M : SetPre (theta m)} {N : SetPre (theta n)}
    {s : M.obj (topGlobe m).obj} {r : N.obj (topGlobe n).obj}
    (e : FibreChange (N := M) (M := N) s r) (h : Fibre.Rigid M s)

def transportAll (e : FibreChange (N := M) (M := N) s r) (h : Fibre.Rigid M s) :
    IsoCat (Labelled M s) (Labelled N r) :=
  ((strictIso h).trans (iso e.all)).trans (strictIso (e.rigid h)).symm

def transportProper (e : FibreChange (N := M) (M := N) s r) (h : Fibre.Rigid M s) :
    IsoCat (Punctured M s) (Punctured N r) :=
  ((puncturedIso h).trans (iso e.proper)).trans (puncturedIso (e.rigid h)).symm

theorem transport_object (p : Labelled M s) :
    ((transportAll e h).functor.obj p).data = e.all.to p.data := rfl

theorem transport_proper_object (p : Punctured M s) :
    ((transportProper e h).functor.obj p).obj.data = e.all.to p.obj.data := rfl

end
end WeakUnits.Geometry.Subdivision
