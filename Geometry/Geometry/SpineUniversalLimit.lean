module
public import Geometry.SpineUniversalMap

@[expose] public section

/-! # The Segal comparison is induced by the iterated pullback -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Spine
variable {P : Rows n} (h : Inner A) (L : Strings (series A) m)

theorem universal_unique (u : L.pt ⟶ stringRow A m) (v : ∀ i, u ≫ (fork A m).ι i = L.ι i) :
    u = universal h L := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  apply separate
  · intro j
    have e : (u ≫ vertex j) ≫ collapse (Z A) = assignment h L j ≫ collapse (Z A) := by
      rw [Category.assoc,assignment_eq]
      exact v (Sum.inl j)
    have := (iso_iff (Z A)).mp h.zero
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((cancel_mono (collapse (Z A))).mp e) p) x
  intro j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (v (Sum.inr j)) p) x

def limit (h : Inner A) (m : ℕ) : IsLimit (fork A m) :=
  Multifork.IsLimit.mk _ (universal h) (universal_fac h) (universal_unique h)

theorem canonical (h : Inner A) (m : ℕ) :
    (limit h m).lift (cone (series A) m) = h.comparison m :=
  (universal_unique h (cone (series A) m) (h.comparison m) (factor (m := m) h)).symm

theorem criterion (A : Rows (n+1)) :
    admissible (n+1) A ↔ ∃ h : Inner A,
      ∀ m, maps n ((limit h m).lift (cone (series A) m)) := by
  simp only [canonical]
  exact rows_iff A

end Spine
end
end WeakUnits.Geometry.Multi.Iteration
