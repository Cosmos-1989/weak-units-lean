module
public import Geometry.FunctionComponents

@[expose] public section

/-! # The component projection on the mathlib internal hom -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

open MonoidalClosed

theorem trivial_iso (e : K ≅ L) : Trivial e.hom := by
  apply (trivial_iff _).mpr
  have a (n) (x : (fromSet K).obj n) : (extract e.inv).app ((extract e.hom).app x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) x
  have b (n) (x : (fromSet L).obj n) : (extract e.hom).app ((extract e.inv).app x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)) x
  apply Pasting.TrivialFibration.of_bijective (p := extract e.hom)
  · exact fun n => Function.LeftInverse.injective (a n)
  · exact fun n x => ⟨_,b n x⟩

def internalClass (K L : SSet.{0}) : (ihom K).obj L ⟶ discrete (π₀ K → π₀ L) :=
  (internal K L).inv ≫ classify K L

theorem internal_trivial (K : SSet.{0}) (h : ZeroType L) :
    Trivial (internalClass K L) := by
  rw [internalClass,trivial_iff,Sites.extract_comp]
  exact Pasting.TrivialFibration.seq ((trivial_iff _).mp (trivial_iso (internal K L).symm))
    ((trivial_iff _).mp (classify_trivial K h))

theorem internal_zero (K : SSet.{0}) (h : ZeroType L) : ZeroType ((ihom K).obj L) :=
  (zero_iff _).mpr (Pasting.TrivialFibration.truncated
    (p := extract (internalClass K L)) ((trivial_iff _).mp (internal_trivial K h)))

def represented (f : K ⟶ L) : ((ihom K).obj L) _⦋0⦌ :=
  (internal K L).hom.app _ (vertexMap f)

theorem compare_vertex {r : K ⟶ L} {s : L ⟶ M} {t : K ⟶ M}
    (a : r ≫ s = t) (x : K _⦋0⦌) :
    s.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) = t.app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app a (op ⦋0⦌)) x

theorem internal_vertex (f : K ⟶ L) :
    (internalClass K L).app (op ⦋0⦌) (represented f) = mapπ₀ f := by
  have e : (internal K L).hom ≫ internalClass K L = classify K L := by
    rw [internalClass,Iso.hom_inv_id_assoc]
  unfold represented
  rw [compare_vertex e]
  exact classify_vertex f

end
end WeakUnits.Geometry.Small
