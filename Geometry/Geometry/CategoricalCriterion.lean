module
public import Geometry.CoherentInverses
public import Geometry.NamedIntervals

@[expose] public section

/-! # A categorical equivalence of quasicategories has a coherent simplicial inverse -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

theorem between [K.Quasicategory] {x y : K.HomotopyCategory} (u : x ≅ y) :
    ∃ v : interval ⟶ K,
      (mapHomotopyCategory v).obj (HomotopyCategory.mk (bit 0)) = x ∧
      (mapHomotopyCategory v).obj (HomotopyCategory.mk (bit 1)) = y := by
  let a := HomotopyCategory.objEquiv x
  let b := HomotopyCategory.objEquiv y
  obtain ⟨r,h⟩ := single (K := K) (x := a) (y := b) u.hom
  have k : IsIso (HomotopyCategory.homMk r) := by rw [h]; exact u.isIso_hom
  obtain ⟨v,e⟩ := Joyal.extend r k
  have t : ((arc 0 1).map v).edge = r.edge := e
  have l := ((arc 0 1).map v).src_eq.symm.trans ((congrArg (K.δ 1) t).trans r.src_eq)
  have m := ((arc 0 1).map v).tgt_eq.symm.trans ((congrArg (K.δ 0) t).trans r.tgt_eq)
  exact ⟨v,congrArg HomotopyCategory.mk l,congrArg HomotopyCategory.mk m⟩

theorem Same.related [L.Quasicategory] (u : Same f g) : Related f g := by
  obtain ⟨t,l,r⟩ := between u.some
  exact ⟨family t,family_at t 0 l,family_at t 1 r⟩

theorem same_iff [L.Quasicategory] : Same f g ↔ Related f g :=
  ⟨Same.related,Related.same⟩

theorem categorical_iff [K.Quasicategory] [L.Quasicategory] :
    Categorical f ↔ ∃ s : L ⟶ K, Inverses f s := by
  constructor
  · intro h
    obtain ⟨s,l,r⟩ := h.inverse
    exact ⟨s,l.related,r.related⟩
  rintro ⟨s,h⟩
  exact h.categorical

theorem Categorical.onSources [K.Quasicategory] [L.Quasicategory]
    (h : Categorical f) (P : SSet.{u}) :
    Categorical ((ihom P).map f) := by
  obtain ⟨s,d⟩ := categorical_iff.mp h
  exact (d.after P).categorical

theorem Categorical.onTargets [K.Quasicategory] [L.Quasicategory]
    (h : Categorical f) (P : SSet.{u}) :
    Categorical ((pre f).app P) := by
  obtain ⟨s,d⟩ := categorical_iff.mp h
  exact (d.before P).categorical

end
end WeakUnits.Geometry.SimplicialHo
