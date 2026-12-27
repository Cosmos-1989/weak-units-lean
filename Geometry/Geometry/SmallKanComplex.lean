module
public import Geometry.SmallHomotopies
public import Geometry.Kan
public import WeakUnits.HornCriterion

@[expose] public section

/-! # The small cylinder tests are equivalent to Mathlib Kan fibrancy -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

open HomotopicalAlgebra SSet.modelCategoryQuillen
open Pasting (PartialMap KanObject full)
open Pasting.Horn (horn includeHorn object_test)
variable {n k : ℕ} {i : Fin (n+1)}

def encode (a : Pasting.Arrow k n) : (Δ[n] : SSet.{0}) _⦋k⦌ :=
  stdSimplex.objEquiv.symm (simplexHom a)

def decode (s : (Δ[n] : SSet.{0}) _⦋k⦌) : Pasting.Arrow k n :=
  operator (stdSimplex.objEquiv s)

theorem encode_decode (s : (Δ[n] : SSet.{0}) _⦋k⦌) : encode (decode s) = s :=
  stdSimplex.ext _ _ fun _ => rfl

theorem horn_iff (s : (Δ[n] : SSet.{0}) _⦋k⦌) :
    s ∈ Λ[n,i].obj (op ⦋k⦌) ↔ (horn n i.val).has (decode s) := by
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j,e,h⟩
    refine ⟨j.val,Nat.le_of_lt_succ j.isLt,fun a => e (Fin.ext a),?_⟩
    intro a ha w
    exact h ⟨⟨a,Nat.lt_succ_of_le ha⟩,Fin.ext w⟩
  rintro ⟨j,hj,e,h⟩
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,fun a => e (congrArg Fin.val a),?_⟩
  rintro ⟨x,w⟩
  exact h x.val (Nat.le_of_lt_succ x.isLt) (congrArg Fin.val w)

def onHorn (a : (Λ[n,i] : SSet) ⟶ diagram X) : PartialMap (horn n i.val) X where
  val {k} t h := a.app (op ⦋k⦌) ⟨encode t,(horn_iff _).mpr h⟩
  natural {_ k} f t h := ConcreteCategory.congr_hom (a.naturality (simplexHom f).op)
    (⟨encode t,(horn_iff _).mpr h⟩ : (Λ[n,i] : SSet) _⦋k⦌)

def onSimplex (a : PartialMap (full (Pasting.simplex n)) X) : Δ[n] ⟶ diagram X where
  app _ := ↾fun t => a.val (decode t) trivial
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro t
    exact a.natural (operator f.unop) (decode t) trivial

theorem kan (h : KanObject X) : KanComplex (diagram X) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ t
  simp only [J,MorphismProperty.iSup_iff] at t
  obtain ⟨n,⟨j⟩⟩ := t
  refine ⟨fun {a _} _ => ?_⟩
  obtain ⟨b,l⟩ := (object_test _).mp h (n+1) j.val (Nat.succ_pos _)
    (Nat.le_of_lt_succ j.isLt) (onHorn a)
  refine ⟨⟨onSimplex b,?_,by subsingleton⟩⟩
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  exact (Pasting.val_eq l (decode z.val) ((horn_iff _).mp z.property)).trans
    (congrArg (a.app k) (Subtype.ext (encode_decode z.val)))

theorem kan_iff : KanComplex K ↔ KanObject (fromSet K) := by
  refine ⟨fun _ => kan_fromSet K,fun h => ?_⟩
  exact (representation K) ▸ kan h

end Small
end
end WeakUnits.Geometry
