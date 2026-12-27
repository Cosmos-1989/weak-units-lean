module
public import WeakUnits.DirectRows

@[expose] public section

/-! # The iterated Segal and completeness tests without a change of indexing category -/

namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
open Multi
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section

open Strings (endpoints)
open Pasting (Meets IdentityFamilies)

def unit (Y : Pre (delta C)) := along Y C.pt (Pasting.Graph.collapse 1)
def src (Y : Pre (delta C)) := (string Y 1 C.pt).src (Fin.last 0)

/-- The outer identity degeneracy covers a union of components up to
homotopy. The middle edge of a two-out-of-six diagram lies in it. -/
def Complete (Y : Pre (delta C)) : Prop :=
  IdentityFamilies (unit Y) (src Y) ∧
  ∀ t : (Y.obj (3,C.pt)).obj 0,
    Meets (unit Y) ((along Y C.pt (endpoints 0 2 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 3 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 2 (by decide) (by decide))).app t)

def Iterated : (n : Nat) → Pre (product n) → Prop
  | 0, U => InjectiveFor WeakMap U
  | n+1, U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Complete U ∧ ∀ a, Iterated n (row (C := product n) U a)

open Pasting (meets_iff injective_iff identityFamilies_iff)
open Prolong.Full (AxisComplete)

theorem split (Y : Pre (delta C)) :
    (unit Y).thenMap (src Y) = Pasting.identity _ := by
  apply Map.ext
  intro n z
  refine (Y.comp (x := (0,C.pt)) (y := (1,C.pt)) (z := (0,C.pt))
    (Arrow.pick 0,C.unit C.pt) (Pasting.Graph.collapse 1,C.unit C.pt) z).trans ?_
  have e : (delta C).mul (x := (0,C.pt)) (y := (1,C.pt)) (z := (0,C.pt))
      (Arrow.pick 0,C.unit C.pt) (Pasting.Graph.collapse 1,C.unit C.pt) = (delta C).unit (0,C.pt) :=
    Prod.ext Arrow.zero (C.left _)
  rw [e]
  exact Y.ident _

theorem complete_iff : Complete Y ↔ AxisComplete Y := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(identityFamilies_iff (split Y)).mp h,
      fun t v w => meets_iff.mp (k t (meets_iff.mpr v) (meets_iff.mpr w))⟩
  intro h
  exact ⟨(identityFamilies_iff (split Y)).mpr h.test,
    fun t v w => meets_iff.mpr (h.contains t (meets_iff.mp v) (meets_iff.mp w))⟩

theorem iterated_iff (U : Pre (product n)) : Iterated n U ↔ Fold n U := by
  induction n with
  | zero => exact injective_iff U
  | succ n ih =>
    rw [Iterated,Fold]
    constructor
    · rintro ⟨k,z,s,c,a⟩
      exact ⟨⟨(injective_iff _).mp k,z,spines_iff.mp s⟩,complete_iff.mp c,
        fun i => (ih _).mp (a i)⟩
    rintro ⟨r,c,a⟩
    exact ⟨(injective_iff _).mpr r.injective,r.zero,spines_iff.mpr r.spines,
      complete_iff.mpr c,fun i => (ih _).mpr (a i)⟩

end
end WeakUnits.Theta.Positive.Rect.Direct
