module
public import WeakUnits.PuncturedBundle

@[expose] public section

/-! # Cone extensions for punctured bundles and joins with them -/
namespace WeakUnits.CutMaps.OrderIso
open Join
variable {X Y : Thin}

def prepend (F : OrderIso X Y) (A : Thin) : OrderIso (sum A X) (sum A Y) where
  to := Sum.map id F.to
  reflect := by
    intro x y
    cases x <;> cases y <;> first | exact Iff.rfl | exact F.reflect _ _
  inj := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    exact congrArg Sum.inr (F.inj (Sum.inr.inj h))
  onto := by
    rintro (x|y)
    · exact ⟨.inl x,rfl⟩
    obtain ⟨x,rfl⟩ := F.onto y
    exact ⟨.inr x,rfl⟩

end WeakUnits.CutMaps.OrderIso

namespace WeakUnits.Join
open CutMaps Cutting
variable {B : Thin} {E : Type} {S : Slots E B} {R : E → E → Prop}

def Joins (X : Thin) := ∀ A : Thin, Conical (sum A X)

theorem Joins.of_iso {X Y : Thin} (F : OrderIso X Y) (h : Joins Y) : Joins X :=
  fun A => (F.prepend A).conical (h A)

namespace Slots.Origin
variable (o : S.Origin) (ev : Listed E) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x))

include o ev b j
theorem joined (h : Contracts (flags (Subdivision.ideals R)) ∨ Contracts B.rest) :
    Conical (Family.bundle S R).rest ∧ Joins (Family.bundle S R).rest := by
  let F := OrderIso.refl B.rest
  let U := S.along F
  let g := (o.iso R F ev b j).symm
  have t := Thin.rest_finite b
  exact ⟨g.conical ((U.diagram R).conical t h),
    Joins.of_iso g (fun A => (U.diagram R).contract_prepend (U.strictZero R) A t h)⟩

theorem over_join (h : Joins B.rest) : Conical (Family.bundle S R).rest := by
  let F := OrderIso.refl B.rest
  intro X K V kan
  exact (o.iso R F ev b j).symm.conical
    (((S.along F).diagram R).of_join (Thin.rest_finite b) (h _)) kan

end Slots.Origin
end WeakUnits.Join

namespace WeakUnits.Cutting
open CutMaps Words Join
variable {B : Thin} {G C : Type} {M : Model G C} {K : Book M} {a : C} {S : Allocation B}

def Assembly.origin (U : Assembly K a S) (b : B.Obj) (h : B.First b)
    (j : S.J b) (k : ∀ i, i = j) : U.slots.Origin where
  point := b
  first := h
  index := j
  sole := k
  full x := by
    obtain ⟨i,w,y,t⟩ := (U.whole b).full x
    obtain rfl := k i
    exact ⟨w,y,t⟩

theorem Assembly.finite (U : Assembly K a S) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x)) :
    FiniteOrder U.Bundle :=
  U.slots.bundle_finite _ (K.listed a) b j

theorem Assembly.comparable (U : Assembly K a S) (o : U.slots.Origin)
    (b : FiniteOrder B) (j : ∀ x, Listed (S.J x)) (h : ∃ i j, K.R a i j) :
    Conical U.Bundle.rest ∧ Joins U.Bundle.rest :=
  o.joined (K.listed a) b j (.inl (Join.comparable (K.D a).irr (K.D a).trans (K.listed a) h))

end WeakUnits.Cutting
