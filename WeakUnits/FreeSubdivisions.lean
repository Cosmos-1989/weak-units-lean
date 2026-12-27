module
public import WeakUnits.NoGeneratorCuts
public import WeakUnits.ComputadPartitions
public import WeakUnits.SubdivisionJoin

@[expose] public section

/-! # The ordered partition, join and contractibility theorems for any free presentation -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

private theorem transport {I J K : Thin} (e : OrderIso I J) (f : Map J K)
    (h : HEquiv (induced f)) : HEquiv (induced (thenMap e.forward f)) :=
  (Pasting.Shape.criterion _).mpr
    (KanTest.comp (KanTest.of_equiv (Join.Nerves.iso_equiv e)) ((Pasting.Shape.criterion _).mp h))

theorem proposition_4_3_paths (x : X.Arrow₁) (a : X.composite₁ x) :
    Acyclic (typeOf (Fibre.proper X.nerve₁ x)) :=
  Join.Nerves.conical (X.conical₁ x a)

theorem proposition_4_3_plane (x : X.Arrow₂) (a : X.composite₂ x) :
    Acyclic (typeOf (Fibre.proper X.nerve₂ x)) :=
  Join.Nerves.conical (X.conical₂ x a)

def partitions₂ (x : X.Arrow₂) : OrderIso (Fibre.all X.nerve₂ x)
    (planeAssembly (X.read₂ x).principal.val).Partitions :=
  (Fibre.exchange X.present₂.iso rfl).trans (Computad.PlanarFibre.partitions (X.read₂ x))

theorem count₂ (x : X.Arrow₂) (a : X.genuine₂ x) :
    (X.read₂ x).principal.val.count ≠ 0 := (X.old₂ x).mp a

def collapse₂ (x : X.Arrow₂) (a : X.genuine₂ x) :
    Map (Fibre.proper X.nerve₂ x) (planeJoin (X.read₂ x).principal.val) :=
  thenMap (Fibre.exchangeProper X.present₂.iso rfl).forward (Computad.compare₂ _ (X.count₂ x a))

theorem join₂ (x : X.Arrow₂) (a : X.genuine₂ x) :
    HEquiv (induced (X.collapse₂ x a)) :=
  transport _ _ (Computad.join₂ (X.read₂ x) (X.count₂ x a))

theorem lemma_4_2_plane (x : X.Arrow₂) (a : X.genuine₂ x) :
    HEquiv (comparison (A := flags (WeakUnits.Subdivision.ideals
      ((planeBook (rules X.newPos)).R (X.read₂ x).principal.val)))
      (B := (Column.bases (free (rules X.newPos)).row (X.read₂ x).principal.val).rest)
      (X.collapse₂ x a)) :=
  Join.Nerves.join_equiv _ (X.join₂ x a)

theorem proposition_4_3_space (x : X.Arrow₃) (a : X.composite₃ x) :
    Acyclic (typeOf (Fibre.proper X.nerve₃ x)) :=
  Join.Nerves.conical (X.conical₃ x a)

def partitions₃ (x : X.Arrow₃) : OrderIso (Fibre.all X.nerve₃ x)
    (spaceAssembly (X.read₃ x).principal.val).Partitions :=
  (Fibre.exchange X.present₃.iso rfl).trans (Computad.SpatialFibre.partitions (X.read₃ x))

theorem count₃ (x : X.Arrow₃) (a : X.genuine₃ x) :
    (X.read₃ x).principal.val.count ≠ 0 := (X.old₃ x).mp a

def collapse₃ (x : X.Arrow₃) (a : X.genuine₃ x) :
    Map (Fibre.proper X.nerve₃ x) (spaceJoin (X.read₃ x).principal.val) :=
  thenMap (Fibre.exchangeProper X.present₃.iso rfl).forward (Computad.compare₃ _ (X.count₃ x a))

theorem join₃ (x : X.Arrow₃) (a : X.genuine₃ x) :
    HEquiv (induced (X.collapse₃ x a)) :=
  transport _ _ (Computad.join₃ (X.read₃ x) (X.count₃ x a))

theorem lemma_4_2_space (x : X.Arrow₃) (a : X.genuine₃ x) :
    HEquiv (comparison (A := flags (WeakUnits.Subdivision.ideals
      ((spaceBook (volume (C := stageTwo X.newPos) X.newAdm)).R (X.read₃ x).principal.val)))
      (B := (Over.all (strict (volume (C := stageTwo X.newPos) X.newAdm)).high.stack (X.read₃ x).principal.val).rest)
      (X.collapse₃ x a)) :=
  Join.Nerves.join_equiv _ (X.join₃ x a)

end FreeTower

end
end WeakUnits.Rewriting
