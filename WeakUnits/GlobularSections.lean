module
public import WeakUnits.GlobularLocalization

@[expose] public section

/-! # Relative sections for complete Θ, four-fold and Tamsamani targets of the tower functor -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
noncomputable section
open Rect.Multi (truncated four realizeFour)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Coordinates.Completion (toTam)
open Tamsamani.Recursive.Essential (sets)
open Ordinary (RelFun)
open Rezk.Kan (MG.Equivalence)
open FourNerve (toTower)

open Rewriting.Construction.Tower.Replacement
open Rect.Multi (chooseFour split_four)
open Tamsamani.Coordinates.Completion (fromTam tamsamani_section)
open Rezk (NaturalChain)

def fromTheta : RelFun (truncated 4).source (source 4) := sectionFunctor.follow toTower

def fromFolded : RelFun four (source 4) := chooseFour.follow toTower

def fromSets : RelFun (sets.{0} 4) (source 4) := fromTam.follow toTower

theorem section_theta :
    NaturalChain (.identity (truncated 4).source) (fromTheta.follow (realization 4)) := by
  exact (congrArg (fun F : RelFun withHoms models => NaturalChain (.identity models)
    (sectionFunctor.follow F)) FourNerve.realization_eq).mpr section_chain

theorem section_folded :
    NaturalChain (.identity four) (fromFolded.follow (folded 4)) := by
  change NaturalChain _ (chooseFour.follow (toTower.follow (folded 4)))
  rw [folded_eq]
  exact split_four

theorem section_sets :
    NaturalChain (.identity (sets.{0} 4)) (fromSets.follow (toSets 4)) := by
  change NaturalChain _ (fromTam.follow (toTower.follow (toSets 4)))
  rw [sets_eq]
  exact tamsamani_section

theorem reflects_theta {X Y : models.Obj} (p : models.Hom X Y) :
    (source 4).weak (fromTheta.map p) ↔ models.weak p :=
  (FourNerve.detects_morphism (sectionFunctor.map p)).trans (section_iff p)

end
end WeakUnits.Cells.Native.Globular
