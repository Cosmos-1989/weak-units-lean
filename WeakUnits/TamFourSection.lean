module
public import WeakUnits.TamNerveEquivalence

@[expose] public section

/-! # A relative section on the Tamsamani side in dimension four -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion

open Ordinary (RelFun EssentiallySurjective)
open Recursive.Essential (sets sets_closed)
open Rezk (NaturalChain nerveMap VPath)
open Rewriting.Construction.Tower.Replacement (withHoms withHoms_laws)
open Cells.Native.FourNerve (Recursive)

def toTam : RelFun withHoms (sets.{0} 4) := realizeFour.follow (discretize 4)

def fromTam : RelFun (sets.{0} 4) withHoms := (realize 4).follow chooseFour

theorem detects {x y : withHoms.Obj} (f : withHoms.Hom x y) :
    (sets 4).weak (toTam.map f) ↔ Recursive.DK f.property :=
  (Coordinates.reflects (A := realizeFour.obj x) (B := realizeFour.obj y)
    (realizeFour.map f)).trans (four_dk f)

theorem tamsamani_section :
    NaturalChain (.identity (sets.{0} 4)) (fromTam.follow toTam) :=
  Rezk.sections (R := realizeFour) (Q := chooseFour) (R' := discretize 4)
    (Q' := realize 4) split_four (discrete_chain 4)

theorem section_path :
    VPath (Hom.id _) ((nerveMap fromTam).comp (nerveMap toTam)) :=
  tamsamani_section.nervePath (sets_closed 4)

theorem split_ordinary :
    EssentiallySurjective toTam.induced ∧
    (∀ a b, Function.Injective (fromTam.induced.map (a := a) (b := b))) ∧
    ∀ a b, Function.Surjective (toTam.induced.map (a := fromTam.obj a) (b := fromTam.obj b)) :=
  (Ordinary.ordinary_section toTam fromTam tamsamani_section.global).2

open Rezk.NerveTest (postcompose right_homotopy)

theorem split_tests (J : CutMaps.Thin) (k : Nat) :
    Function.RightInverse (postcompose fromTam (sets_laws 4) withHoms_laws J k)
      (postcompose toTam withHoms_laws (sets_laws 4) J k) := by
  intro y
  exact Quotient.inductionOn y fun g => Quotient.sound
    (.rev (right_homotopy toTam fromTam (sets_laws 4) tamsamani_section g))

theorem strict_composite :
    NaturalChain (realizeFour.follow chooseFour) (toTam.follow fromTam) :=
  (complete_chain 4).whisker realizeFour chooseFour

end Completion
end
end WeakUnits.Tamsamani.Coordinates
