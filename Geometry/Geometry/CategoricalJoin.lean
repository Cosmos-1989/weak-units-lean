module
public import Geometry.ThinCategories
public import Mathlib.CategoryTheory.Join.Basic

@[expose] public section

/-! # The ordinal sum and Mathlib's categorical join -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open WeakUnits.Join (sum)
abbrev Joined (I J : Thin) := CategoryTheory.Join (Obj I) (Obj J)

theorem join_ext {x y : Joined I J} (f g : x ⟶ y) : f = g := by
  cases x <;> cases y
  · exact Subsingleton.elim (α := ULift (_ ⟶ _)) f g
  · exact Subsingleton.elim f g
  · exact (CategoryTheory.Join.false_of_right_to_left f).elim
  · exact Subsingleton.elim (α := ULift (_ ⟶ _)) f g

def toJoinObj (x : Obj (sum I J)) : Joined I J :=
  Sum.elim .left .right x

def fromJoinObj (x : Joined I J) : Obj (sum I J) :=
  match x with
  | .left a => Sum.inl a
  | .right b => Sum.inr b

def toJoin (I J : Thin) : Obj (sum I J) ⥤ Joined I J where
  obj := toJoinObj
  map {x y} f := by
    cases x <;> cases y
    · exact ULift.up (@homOfLE (Obj I) _ _ _ (leOfHom f))
    · exact PUnit.unit
    · exact False.elim (leOfHom f)
    · exact ULift.up (@homOfLE (Obj J) _ _ _ (leOfHom f))
  map_id _ := join_ext _ _
  map_comp _ _ := join_ext _ _

def fromJoin (I J : Thin) : Joined I J ⥤ Obj (sum I J) where
  obj := fromJoinObj
  map {x y} f := by
    apply homOfLE
    cases x <;> cases y
    · exact @leOfHom (Obj I) _ _ _ (ULift.down f)
    · exact True.intro
    · exact CategoryTheory.Join.false_of_right_to_left f
    · exact @leOfHom (Obj J) _ _ _ (ULift.down f)

def joinIso (I J : Thin) : IsoCat (Obj (sum I J)) (Joined I J) where
  functor := toJoin I J
  inverse := fromJoin I J
  unit_eq := functor_ext fun x => by cases x <;> rfl
  counit_eq := CategoryTheory.Functor.ext (fun x => by cases x <;> rfl)
    fun _ _ _ => join_ext _ _

def joinHomeo (I J : Thin) : joinSpace I J ≃ₜ classifying (Joined I J) :=
  ((Geometry.homeo (Join.Nerves.joinIso I J)).symm.trans (homeomorphism _)).trans
    (classifyingIso (joinIso I J))

end
end WeakUnits.Geometry.Subdivision
