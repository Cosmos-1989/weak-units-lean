module
public import WeakUnits.PrincipalFibration
public import WeakUnits.CoherentSolutions
public import WeakUnits.LoopObstruction
public import WeakUnits.PastingTheorem

@[expose] public section

/-! # The obstruction on a principal attachment with proper-part overlaps -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

open Pasting.Fillers (Acyclic)
open Diagram.Base

variable {R : Support C}

structure Proper (S : Stage B) (R : Support C) : Prop where
  nonglobe : ∀ i : S.punctured.Obj, ¬ R.globe i.src
  overlap : ∀ i : S.punctured.Obj, cut B i.label = R.proper i.src

theorem local_acyclic (a : S.Proper R) (k : SegalFibrant R T) (d : Problem B T U)
    (i : S.punctured.Obj) : Acyclic ((S.family d).obj i) := by
  apply Pasting.Fillers.of_trivial_fibration (d.square i.label)
  apply Exact.evaluate_trivial
  rw [a.overlap i]
  exact (exact_mapping _).mpr (k.proper _ (a.nonglobe i))

theorem cone_acyclic (a : S.Proper R) (k : SegalFibrant R T) (d : Problem B T U) :
    Acyclic (S.family d).limit := limit_acyclic (local_acyclic a k d)

abbrev obstruction (S : Stage B) (d : Problem B T U) (s : (S.family d).limit.obj 0) :
    Map (nerve S.punctured) (S.target d) :=
  asMap ((S.based d).projMap.onLimit.app s)

variable (a : S.Proper R) (k : SegalFibrant R T)
include a k

theorem exists_iff (s : (S.family d).limit.obj 0) :
    Nonempty (d.solutions.obj 0) ↔ Null ((S.based d).projMap.onLimit.app s) :=
  (comparison S d k.injective).trans
    ((S.based d).obstruction_iff (local_acyclic a k d) (S.projection_kan d k.injective) s)

theorem obstruction_iff (s : (S.family d).limit.obj 0) :
    Nonempty (d.solutions.obj 0) ↔ ∃ z, Pasting.Homotopic (S.obstruction d s)
      ((Pasting.Fillers.terminate _).thenMap (Pasting.Fillers.basepoint z)) :=
  (exists_iff a k s).trans (null_iff _)

theorem contractible_index (d : Problem B T U) (h : Contracts S.punctured) :
    Acyclic d.solutions :=
  acyclic k.injective ((S.based d).contractible_index (local_acyclic a k d)
    (S.target_kan d k.injective) (S.projection_kan d k.injective) h)

variable {j : S.punctured.Obj} (h : Obstruction.Connected S.punctured.Hom j)

include h

theorem zero_type (z : Pasting.Truncated (S.target d)) : Acyclic d.solutions :=
  acyclic k.injective ((S.based d).zero_type (local_acyclic a k d)
    (S.target_kan d k.injective) (S.projection_kan d k.injective) h z)

theorem one_type (z : OneType (S.target d)) (r : Nonempty (d.solutions.obj 0)) :
    Acyclic d.solutions :=
  acyclic k.injective ((S.based d).one_type (local_acyclic a k d)
    (S.target_kan d k.injective) (S.projection_kan d k.injective) h z
    ((comparison S d k.injective).mp r))

theorem loop_criterion (z : OneType (S.target d)) (s : (S.family d).limit.obj 0)
    (v : (nerve S.punctured).obj 0) :
    Acyclic d.solutions ↔ NullLoops (S.obstruction d s) v :=
  ⟨fun r => (loop_test h (S.target_kan d k.injective) z _ v).mp
      ((exists_iff a k s).mp (Acyclic.point r)),
    fun q => acyclic k.injective (((S.based d).loop_criterion (local_acyclic a k d)
      (S.target_kan d k.injective) (S.projection_kan d k.injective) h z s v).mpr q)⟩

end Stage

end WeakUnits.Theta.Attachment
