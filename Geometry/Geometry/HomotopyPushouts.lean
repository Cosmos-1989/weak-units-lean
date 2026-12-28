module
public import Geometry.MappingPushouts
public import Geometry.SmallKanFibrations

@[expose] public section

/-! # Pushouts with a monic leg give pullbacks of Kan complexes along fibrations -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

open HomotopicalAlgebra SSet.modelCategoryQuillen

theorem pre_fibration (m : CategoryTheory.Mono a) (k : Fibrant L) :
    Fibration (pre a L) :=
  Small.fibration (Positive.Entire.kan ((mono_iff _).mp m) ((fibrant_iff _).mp k))

structure FibrantSquare {A B C D : SSet.{0}} (p : A ⟶ B) (q : A ⟶ C)
    (r : B ⟶ D) (s : C ⟶ D) : Prop where
  pullback : IsPullback p q r s
  northwest : SSet.KanComplex A
  northeast : SSet.KanComplex B
  southwest : SSet.KanComplex C
  southeast : SSet.KanComplex D
  right : Fibration r
  left : Fibration q

theorem fibrant_square (w : IsPushout a b c d) (m : CategoryTheory.Mono a)
    (k : Fibrant L) :
    FibrantSquare (pre c L) (pre d L) (pre a L) (pre b L) := by
  have p := mapping_square w L
  have := pre_fibration m k
  exact ⟨p,Fibrant.mapping k _,Fibrant.mapping k _,Fibrant.mapping k _,Fibrant.mapping k _,
    inferInstance,by
      rw [SSet.modelCategoryQuillen.fibration_iff]
      exact J.rlp.of_isPullback p ((SSet.modelCategoryQuillen.fibration_iff _).mp ‹Fibration (pre a L)›)⟩

end
end WeakUnits.Geometry.Sites
