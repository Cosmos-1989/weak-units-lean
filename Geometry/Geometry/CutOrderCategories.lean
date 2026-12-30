module
public import Geometry.NonemptyCutChains

@[expose] public section

/-! # Order isomorphisms for the nontrivial top factorizations of a strict cell -/
namespace WeakUnits.Geometry.Subdivision.CutOrder
open CategoryTheory
open WeakUnits.CutMaps (Thin Face flags face_eq)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels)
open Words Cutting Orders Factorizations
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
def ofOrder {U V : Type} [Preorder U] [Preorder V] (e : U ≃o V) : IsoCat U V where
  functor := e.monotone.functor
  inverse := e.symm.monotone.functor
  unit_eq := CategoryTheory.Functor.ext (fun u => (e.symm_apply_apply u).symm)
    fun _ _ _ => Subsingleton.elim _ _
  counit_eq := CategoryTheory.Functor.ext (fun v => e.apply_symm_apply v)
    fun _ _ _ => Subsingleton.elim _ _

open StrictTower StrictHistories
open Rewriting (spaceBook)
variable (P : Globes.Internal.Computad) (x : (Globes.cells 3 3).obj P.T)

abbrev Longer := {t : Factors P x // t.terms ≠ [x]}

def factorOrder (h : ¬ Globes.Internal.Old 3 P.k x) :
    Longer P x ≃o Nontrivial (spaceBook P.syntax₃) (P.top x).val where
  toEquiv := (StrictHistories.theorem_3_2 P x h).toEquiv.subtypeEquiv
    (fun t => not_congr (trivial_iff P x h t))
  map_rel_iff' := (StrictHistories.theorem_3_2 P x h).map_rel_iff

def factorSupport (h : ¬ Globes.Internal.Old 3 P.k x) :
    Longer P x ≃o StrictComputad.VolumeCuts.Flags P x :=
  (factorOrder P x h).trans (flagOrder _ _)

theorem factor_key (h : ¬ Globes.Internal.Old 3 P.k x) (u : Longer P x)
    (p : (WeakUnits.Subdivision.ideals ((spaceBook P.syntax₃).R (P.top x).val)).Obj) :
    (support (factorOrder P x h u)).has p ↔
      lower (K := spaceBook P.syntax₃) (a := (P.top x).val) p.property.1 ∈
        (StrictHistories.theorem_3_2 P x h u.val).flag.val := key_iff _ _

end
end WeakUnits.Geometry.Subdivision.CutOrder
