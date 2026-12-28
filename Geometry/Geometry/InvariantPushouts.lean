module
public import Geometry.HomotopyCartesianness
public import Geometry.HomotopyPushouts
public import Geometry.PresheafWeakMaps

@[expose] public section

/-! # Gluing weak equivalences of presheaves across a monic leg -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

namespace Cobase
variable {F' G' H' K' : Full C} {a' : F' ⟶ G'} {b' : F' ⟶ H'}
    {c' : G' ⟶ K'} {d' : H' ⟶ K'}
    {x : F ⟶ F'} {y : G ⟶ G'} {z : H ⟶ H'} {u : K ⟶ K'}

structure Cube (a : F ⟶ G) (b : F ⟶ H) (c : G ⟶ K) (d : H ⟶ K)
    (a' : F' ⟶ G') (b' : F' ⟶ H') (c' : G' ⟶ K') (d' : H' ⟶ K')
    (x : F ⟶ F') (y : G ⟶ G') (z : H ⟶ H') (u : K ⟶ K') : Prop where
  left : IsPushout a b c d
  right : IsPushout a' b' c' d'
  before : CategoryTheory.Mono a
  after : CategoryTheory.Mono a'
  top : x ≫ a' = a ≫ y
  front : x ≫ b' = b ≫ z
  back : y ≫ c' = c ≫ u
  bottom : z ≫ d' = d ≫ u

variable (w : Cube a b c d a' b' c' d' x y z u)
include w

theorem test (P : Presented C) (p : P.tested x) (q : P.tested y) (s : P.tested z) :
    P.tested u := by
  apply (P.tested_iff _).mpr
  intro T k
  have m : InjectiveFibrant (read T) := (fibrant_iff _).mp (P.agrees.fibrant k)
  apply Small.equivalence.mpr
  refine Small.Pullbacks.invariant (mapping_square w.right T) (mapping_square w.left T)
    (Positive.Entire.kan ((mono_iff _).mp w.after) m)
    (Positive.Entire.kan ((mono_iff _).mp w.before) m)
    (Positive.Entire.mapping_kan _ m) (Positive.Entire.mapping_kan _ m)
    (Positive.Entire.mapping_kan _ m) (Positive.Entire.mapping_kan _ m) ?_ ?_ ?_ ?_
    (Small.equivalence.mp ((P.tested_iff _).mp q T k))
    (Small.equivalence.mp ((P.tested_iff _).mp s T k))
    (Small.equivalence.mp ((P.tested_iff _).mp p T k))
  · exact congrArg (fun r => pre r T) w.back.symm
  · exact congrArg (fun r => pre r T) w.bottom.symm
  · exact congrArg (fun r => pre r T) w.top.symm
  exact congrArg (fun r => pre r T) w.front

theorem objectwise (p : pointwise C x) (q : pointwise C y) (s : pointwise C z) :
    pointwise C u :=
  (Presented.basic_iff _).mp (test w _ ((Presented.basic_iff _).mpr p)
    ((Presented.basic_iff _).mpr q) ((Presented.basic_iff _).mpr s))

end Cobase
end
end WeakUnits.Geometry.Sites
