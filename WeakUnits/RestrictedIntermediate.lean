module
public import WeakUnits.IntermediateFibreSpan
public import WeakUnits.BasedRestrictionEquivalence

@[expose] public section

/-! # The obstruction on subdiagrams of presentations and comparison of extensions -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}
variable (S : Stage B) (d : Problem B T U) {I : Category.{0,0}} (F : Ordinary.Fun I S.punctured)

def restrictSolution : Map d.solutions ((S.based d).reindex F).limit.space :=
  (S.compare d).thenMap ((S.based d).restrict F).map

theorem restrict_obstruction (a : (choices S d).obj 0) :
    Diagram.Base.asMap (((S.based d).reindex F).projMap.onLimit.app
      (((S.family d).restrict F).app ((unpack S d).app a))) =
        (induced F).thenMap (obstruction a) := rfl

variable {R : Support C} (u : S.Proper R) (fibrant : SegalFibrant R T)
include u fibrant

theorem restrict_equiv (h : HEquiv (induced F)) : HEquiv (restrictSolution S d F) :=
  (S.compare_equiv d fibrant.injective).comp
    ((S.based d).based_restriction_equiv F (local_acyclic u fibrant d)
      (S.projection_kan d fibrant.injective) h (S.target_kan _ fibrant.injective))

theorem restricted_fibre (a : (choices S d).obj 0) :
    ∃ e : Map ((S.based d).reindex F).limit.space
      (Diagram.Base.fibreOfConstants ((induced F).thenMap (obstruction a))), HEquiv e ∧
      e.thenMap (Pasting.Fork.last _ _) = ((S.based d).reindex F).limit.proj := by
  rw [← restrict_obstruction S d F a]
  unfold Diagram.Base.fibreOfConstants
  rw [Diagram.Base.named_readCone]
  exact ((S.based d).reindex F).cone_equivalence _
    (fun i => local_acyclic u fibrant d (F.obj i))
    (fun i => S.projection_kan d fibrant.injective (F.obj i))

end Stage.Intermediate

end WeakUnits.Theta.Attachment
