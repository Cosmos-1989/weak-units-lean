module
public import WeakUnits.FoldedTruncation
public import WeakUnits.RecursiveSection
public import WeakUnits.ChainComposition

@[expose] public section

/-! # The four-dimensional representation and relative section on complete four-fold spaces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Rewriting.Construction.Representative (W₄ representation)
open Rewriting.Construction.Tower.Replacement (models withHoms realizationFunctor sectionFunctor
  section_chain section_iff realizes_iff withHoms_laws is_iso section_dk)
open Cells.Native.FourNerve (real Recursive)

theorem target_four (U : Pre (product 4)) :
    (truncated 4).member U ↔ Fold 4 U ∧ TopHoms U := truncated_iff U

/-- A direct map of complete four-fold objects realizing the given target.
The only input is a complete diagram with 0-truncated top homs. -/
theorem representation_four (U : Pre (product 4)) (k : Fold 4 U) (t : TopHoms U) :
    ∃ A : Cells.Four, Recursive A ∧
      ∃ f : Transform (model (real A)) U, ∀ x, HEquiv (f.val x) := by
  have g : W₄ (extension U) := ((target_four U).mpr ⟨k,t⟩).2
  obtain ⟨V,e⟩ := representation g
  have r : Recursive V.model := (Cells.Native.FourNerve.recursive_iff _).mpr
    ⟨e.recursive.operations,V.native_comparisons g.1.complete⟩
  refine ⟨V.model,r,?_⟩
  let p := V.isoTo.thenMap (V.compare g.1.complete)
  exact Row.span (replace (multi (real V.model)))
    ((p.pull (rho 4).toFun).thenMap (evaluation U)) (replace_equiv _)
    (fun x => ((is_iso V _).comp (e.equivalence _)).comp (k.counit x)) k.injective

abbrev four := (truncated 4).target
def realizeFour : RelFun withHoms four := realizationFunctor.follow (truncated 4).toFold
def chooseFour : RelFun four withHoms := (truncated 4).fromFold.follow sectionFunctor

theorem split_four :
    NaturalChain (.identity four) (chooseFour.follow realizeFour) :=
  Rezk.sections (R := realizationFunctor) (Q := sectionFunctor)
    (R' := (truncated 4).toFold) (Q' := (truncated 4).fromFold)
    section_chain (truncated 4).target_chain

theorem four_dk {a b : withHoms.Obj} (f : withHoms.Hom a b) :
    four.weak (realizeFour.map f) ↔ Recursive.DK f.property :=
  (model_iff (realizationFunctor.obj a).property.1 (realizationFunctor.obj b).property.1
    (realizationFunctor.map f)).trans ((realizes_iff f).trans (section_dk f))

theorem four_laws : WeakLaws four where
  compose h k x := HEquiv.comp (h x) (k x)
  cancel k hk x := HEquiv.cancel_right (k x) (hk x)

open Rezk.NerveTest (postcompose right_homotopy)
theorem split_four_tests (J : CutMaps.Thin) (k : Nat) :
    Function.RightInverse (postcompose chooseFour four_laws withHoms_laws J k)
      (postcompose realizeFour withHoms_laws four_laws J k) := by
  intro y
  exact Quotient.inductionOn y fun g => Quotient.sound
    (.rev (right_homotopy realizeFour chooseFour four_laws split_four g))

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
