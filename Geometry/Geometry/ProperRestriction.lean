module
public import Geometry.SupportPullbacks
public import Geometry.UniversalDeformation
public import WeakUnits.PastingTheorem

@[expose] public section

/-! # Proper-part restriction over all topological parameters -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace ProperRestriction
variable {C : Theta.Cat} {X : SetPre C} {A B : Part X} {T : Pre C}

/-- Ordinary, enriched and Yoneda forms of the restriction test. -/
theorem restriction (e : Exact T A B) (h : Below A B) :
    Fibrewise.Universal (realize (restrictMap T h)).hom ∧
    Fibrewise.Universal (realize (select T h)).hom :=
  ⟨Fibrewise.universal ((exact_mapping h).mp e),Fibrewise.universal e.select_trivial⟩

structure Extension (T : Pre C) {z : C.Obj} (A : Part (yo (C := C) z)) : Prop where
  test : Exact T A (full _)
  maps : Fibrewise.Universal (realize (restrictMap T (top A))).hom
  labels : Fibrewise.Universal (realize (select T (top A))).hom
  values : Fibrewise.Universal (realize (evaluate T A)).hom
  strict : ∀ a : (Site.space A T).obj 0,
    ContractibleSpace (space (Pasting.Arc.fibre (evaluate T A) a).toSimp)

theorem extend {z : C.Obj} {A : Part (yo (C := C) z)} (e : Exact T A (full _)) :
    Extension T A := by
  obtain ⟨l,r⟩ := restriction e (top A)
  have v := Fibrewise.universal e.evaluate_trivial
  refine ⟨e,l,r,v,fun a => ?_⟩
  let H := SupportChart.fibre (evaluate T A) a
  exact H.contractibleSpace_iff.mpr (v.fibres (vertex _ a))

end ProperRestriction

/-- Every nonglobe, with J specified solely by nonactivity. -/
theorem lemma_5_1 {C : Theta.Cat} {S : Support C} {T : Pre C}
    (f : SegalFibrant S T) (z : C.Obj) (g : ¬ S.globe z) (J : Part (yo (C := C) z))
    (hj : ∀ {x} (u : C.hom x z), J.has u ↔ ¬ S.active u) :
    ProperRestriction.Extension T J := by
  have e : J = S.proper z := by
    apply Site.Part.ext
    intro x u
    exact (hj u).trans (S.proper_iff u).symm
  rw [e]
  exact ProperRestriction.extend ((exact_mapping _).mpr (f.proper z g))

end
end WeakUnits.Geometry
