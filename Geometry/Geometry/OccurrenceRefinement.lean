module
public import Geometry.OccurrenceFactors

@[expose] public section

/-! # The refinement order and its restriction to proper decompositions -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Orders Factorizations
open Rewriting Computad Occurrences
variable {P : Rules} {Z : Three P} {D : Computad Z} {x y : D.graph.Obj}
  {p : D.Top x y}

def chainOf (f : FactorsOf p) := (has_record f).choose

theorem recorded (f : FactorsOf p) : records f (chainOf f) := (has_record f).choose_spec

theorem chain_injective : Function.Injective (chainOf (p := p)) := by
  intro f g e
  exact unique_terms (recorded f) (e.symm ▸ recorded g)

theorem chain_finer (f g : FactorsOf p) :
    chainOf f ≤ chainOf g ↔ Finer (model3 Z) p.val (strip f.terms) (strip g.terms) :=
  (sublist_iff _ _).symm.trans
    ((flags p (nonidentity f)).refine _ _ _ _ (recorded f) (recorded g)).symm

instance : PartialOrder (FactorsOf p) where
  le f g := Finer (model3 Z) p.val (strip f.terms) (strip g.terms)
  le_refl f := (chain_finer f f).mp le_rfl
  le_trans f g k r s := (chain_finer f k).mp
    (le_trans ((chain_finer f g).mpr r) ((chain_finer g k).mpr s))
  le_antisymm f g r s := chain_injective
    (le_antisymm ((chain_finer f g).mpr r) ((chain_finer g f).mpr s))

/-- Section 3.2 with actual sublist refinement on the ideal side and
common-history refinement on the factorization side. -/
def decomposition (h : p ≠ D.id₃ (D.src p)) : FactorsOf p ≃o ChainsAt p :=
  OrderIso.ofBijective chainOf ⟨chain_injective,fun u =>
    ⟨(has_terms h u).choose,
      unique_record (recorded _) (has_terms h u).choose_spec⟩⟩ chain_finer

theorem decomposition_iff (h : p ≠ D.id₃ (D.src p)) (f : FactorsOf p) (u : ChainsAt p) :
    decomposition h f = u ↔ records f u :=
  ⟨fun r => r ▸ show records f (decomposition h f) from recorded f,
    fun r => unique_record (recorded f) r⟩

theorem singleton_iff (f : FactorsOf p) :
    f.terms = [p] ↔ (chainOf f).flag.val = [] := by
  rw [(flags p (nonidentity f)).trivial _ _ (recorded f)]
  exact List.map_eq_nil_iff

def properDecomposition (h : p ≠ D.id₃ (D.src p)) :
    {f : FactorsOf p // f.terms ≠ [p]} ≃o {u : ChainsAt p // u.flag.val ≠ []} :=
  let d := decomposition h
  { toFun := fun f => ⟨d f.val,mt (singleton_iff f.val).mpr f.property⟩
    invFun := fun u => ⟨d.symm u.val,fun e => u.property (by
      have w : (d (d.symm u.val)).flag.val = [] := (singleton_iff _).mp e
      rwa [d.apply_symm_apply] at w)⟩
    left_inv := fun f => Subtype.ext (d.symm_apply_apply f.val)
    right_inv := fun u => Subtype.ext (d.apply_symm_apply u.val)
    map_rel_iff' := d.map_rel_iff }

end
end WeakUnits.Geometry.Occurrence
