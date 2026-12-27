module
public import Geometry.ActivePresentations
public import WeakUnits.FreeCollapseTest

@[expose] public section

/-! # Dimension-preserving labellings of free nerves and the initial globe -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta Site Collapse Dimension
namespace Labelled
variable {N M : SetPre (theta n)} {r : N.obj (topGlobe n).obj}
    {s : M.obj (topGlobe n).obj}

abbrev Charts (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  {p : Σ z, N.obj z // OnGenerators N p.2 ∧ total (X := N) p.2 = r}

/-- Each dimension-preserving chart occurs once and every object is such
a chart. Shape and label are unchanged in both directions. -/
def charts (k : Effective N) (r : N.obj (topGlobe n).obj) : Labelled N r ≃ Charts N r where
  toFun p := ⟨⟨p.data.shape,p.data.label⟩,(k.check _).mpr p.data.nd,p.data.over⟩
  invFun p := ⟨⟨p.val.1,p.val.2,on_generators p.property.1,p.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem preserves (k : Effective N) (p : Labelled N r) :
    OnArrows N p.data.label := all_iff.mpr (k _ p.data.nd)

theorem shape_nd {p q : Labelled N r} (f : p ⟶ q) :
    OnGenerators (yo q.data.shape) f.val :=
  (Effective.check (representable q.data.shape) _).mpr (factor_nd p.data.nd f.property.2)

theorem proper_preimage (k : Effective N) {p q : Labelled N r} (f : p ⟶ q)
    {y} (t : (theta n).hom y p.data.shape) :
    ((Support.thetaSystem n).proper q.data.shape).has ((theta n).mul t f.val) ↔
      ((Support.thetaSystem n).proper p.data.shape).has t :=
  (k.preserved f.property.2 ((k.check _).mpr p.data.nd)).2 t f.property.1

def globe (h : Nondegenerate (Support.thetaSystem n) N r) : Labelled N r :=
  ⟨Fibre.point h⟩

def initial (h : Nondegenerate (Support.thetaSystem n) N r) (u : Fibre.Rigid N r) :
    Limits.IsInitial (globe h) :=
  Limits.IsInitial.ofUniqueHom
    (fun p : Labelled N r => ⟨_,(topGlobe n).active _,p.data.over⟩) (fun _ _ => unique u _ _)

theorem deleted (h : Nondegenerate (Support.thetaSystem n) N r) (p : Labelled N r) :
    proper N r p ↔ p ≠ globe h := by
  apply not_congr
  exact (Fibre.sole h p.data).trans ⟨fun k => congrArg Labelled.mk k,fun k => congrArg data k⟩

def change (e : SetIso N M) (h : e.to.app r = s) : Labelled N r ⥤ Labelled M s where
  obj p := ⟨Fibre.image e h p.data⟩
  map f := ⟨f.val,f.property.1,(Fibre.commutes e _ _ _).mpr f.property.2⟩

theorem same_shape (e : SetIso N M) (h : e.to.app r = s) :
    change e h ⋙ shape M s = shape N r := rfl

def changeIso (e : SetIso N M) (h : e.to.app r = s) (u : Fibre.Rigid M s) :
    IsoCat (Labelled N r) (Labelled M s) where
  functor := change e h
  inverse := change e.symm (Fibre.invert e h)
  unit_eq := CategoryTheory.Functor.ext (fun p => congrArg Labelled.mk (Fibre.restore e h p.data).symm)
    fun _ _ _ => unique (Fibre.rigidity e h u) _ _
  counit_eq := CategoryTheory.Functor.ext (fun p => congrArg Labelled.mk (Fibre.recover e h p.data))
    fun _ _ _ => unique u _ _

def relabelProper (e : SetIso N M) (h : e.to.app r = s) (u : Fibre.Rigid M s) :
    IsoCat (Punctured N r) (Obj (Fibre.proper M s)) :=
  (puncturedIso (Fibre.rigidity e h u)).trans (iso (Fibre.exchangeProper e h))

end Labelled

end
end WeakUnits.Geometry.Subdivision
