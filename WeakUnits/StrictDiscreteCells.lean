module
public import WeakUnits.IntrinsicTopStrings
public import WeakUnits.StrictOccurrenceProducts
public import WeakUnits.FreeAntichains
public import WeakUnits.FlatBases

@[expose] public section

/-! # The discrete part of an internal free strict three-category -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

open Rewriting (spaceBook spaceDiscrete Cell3)

def Independent (a : TopCells 3 P.T) :=
  ∀ i j, ¬ (spaceBook P.syntax₃).R (P.top a).val i j

theorem independent_iff (a : TopCells 3 P.T) :
    P.Independent a ↔ (P.top a).val.Discrete :=
  (spaceDiscrete _).symm

theorem independent_product {d : Axis} (h : P.Product d a b c) :
    P.Independent c ↔ P.Independent a ∧ P.Independent b := by
  obtain ⟨k,e⟩ := P.computation h
  rw [P.independent_iff,P.independent_iff,P.independent_iff,← e]
  exact Axis.discrete_product k

theorem independent_id (x : (cells 3 2).obj P.T) :
    P.Independent (topIdentity 2 P.T x) := by
  apply (P.independent_iff _).mpr
  rw [(Cell3.zero_iff _).mp (P.zero_identity x)]
  exact Cell3.discrete_id _ _

abbrev DiscretePart := {v : TopCells 3 P.T // P.Independent v}

def asAntichain (u : P.DiscretePart) : P.C.AntichainCell :=
  ⟨_,_,(P.top u.val).val,(P.top u.val).property,(P.independent_iff _).mp u.property⟩

def embed (v : P.C.AntichainCell) : P.DiscretePart :=
  ⟨P.pack₃ (x := v.start) (y := v.stop) ⟨v.top,v.walk⟩, by
    apply (P.independent_iff _).mpr
    unfold top
    rw [(P.read_pack₃ _).1]
    exact v.discrete⟩

theorem embed_asAntichain (u : P.DiscretePart) : P.embed (P.asAntichain u) = u :=
  Subtype.ext (P.pack₃_read u.val)

theorem embed_spec (v : P.C.AntichainCell) :
    (P.top (P.embed v).val).val = v.top ∧
    (P.spatial (P.embed v).val).src = v.start ∧
    (P.spatial (P.embed v).val).dst = v.stop :=
  P.read_pack₃ (x := v.start) (y := v.stop) ⟨v.top,v.walk⟩

theorem asAntichain_embed (v : P.C.AntichainCell) : P.asAntichain (P.embed v) = v :=
  AntichainCell.ext (P.embed_spec v).2.1 (P.embed_spec v).1

def expand (p : P.C.barPlane.Globe₂) : P.DiscretePart := P.embed (decodeBar p)
def compress (u : P.DiscretePart) : P.C.barPlane.Globe₂ := encodeBar (P.asAntichain u)

theorem compress_expand (p : P.C.barPlane.Globe₂) : P.compress (P.expand p) = p := by
  rw [compress,expand,P.asAntichain_embed,encode_decode]

theorem expand_compress (u : P.DiscretePart) : P.expand (P.compress u) = u := by
  rw [compress,expand,decode_encode,P.embed_asAntichain]

theorem expand_spec (p : P.C.barPlane.Globe₂) :
    (P.top (P.expand p).val).val = (decodeBar p).top ∧
    (P.spatial (P.expand p).val).src = p.src ∧
    (P.spatial (P.expand p).val).dst = p.dst :=
  P.embed_spec (decodeBar p)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
