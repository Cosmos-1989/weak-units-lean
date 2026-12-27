module
public import Geometry.PartitionGrothendieck
public import Geometry.CategoricalJoin

@[expose] public section

/-! # Strict reindexing of Grothendieck constructions and categorical joins -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

variable {A B C D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]

/-- Reindexing along an isomorphism is bijective even on objects with
dependent fibre coordinates. -/
theorem pre_bijective (F : B ⥤ Cat.{0,0}) (s : IsoCat A B) :
    Function.Bijective (Grothendieck.pre F s.functor).obj := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have e : s.functor.obj a = s.functor.obj b := congrArg Grothendieck.base h
    obtain rfl := s.functor.bijective_obj.1 e
    change (⟨s.functor.obj a,u⟩ : Grothendieck F) = ⟨s.functor.obj a,v⟩ at h
    have l : u = v := eq_of_heq (Grothendieck.mk.inj h).2
    rw [l]
  rintro ⟨b,v⟩
  obtain ⟨a,rfl⟩ := s.functor.bijective_obj.2 b
  exact ⟨⟨a,v⟩,rfl⟩

def preIso (F : B ⥤ Cat.{0,0}) (s : IsoCat A B) :
    IsoCat (Grothendieck (s.functor ⋙ F)) (Grothendieck F) := by
  let e := Grothendieck.preEquivalence F s.toEquivalence
  letI : e.functor.IsIso := { bijective_obj := pre_bijective F s }
  exact e.functor.asIsomorphism

theorem pre_projection (F : B ⥤ Cat.{0,0}) (s : IsoCat A B) :
    (preIso F s).functor ⋙ Grothendieck.forget F =
      Grothendieck.forget (s.functor ⋙ F) ⋙ s.functor := rfl

theorem pair_bijective (s : IsoCat A B) (t : IsoCat C D) :
    Function.Bijective (CategoryTheory.Join.mapPair s.functor t.functor).obj := by
  constructor
  · intro a b k
    cases a <;> cases b
    · exact congrArg CategoryTheory.Join.left (s.functor.bijective_obj.1
        (CategoryTheory.Join.left.inj k))
    · cases k
    · cases k
    · exact congrArg CategoryTheory.Join.right (t.functor.bijective_obj.1
        (CategoryTheory.Join.right.inj k))
  rintro (b|d)
  · obtain ⟨a,rfl⟩ := s.functor.bijective_obj.2 b
    exact ⟨.left a,rfl⟩
  obtain ⟨c,rfl⟩ := t.functor.bijective_obj.2 d
  exact ⟨.right c,rfl⟩

def joinOfIso (s : IsoCat A B) (t : IsoCat C D) :
    IsoCat (CategoryTheory.Join A C) (CategoryTheory.Join B D) := by
  let F := CategoryTheory.Join.mapPair s.functor t.functor
  letI : F.IsIso := { bijective_obj := pair_bijective s t }
  exact F.asIsomorphism

end
end WeakUnits.Geometry.Subdivision
