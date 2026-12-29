module
public import WeakUnits.StrictGlobeReading
public import WeakUnits.TypedPlanes

@[expose] public section

/-! # Legal based paths classify all internal two- and three-cells, including identities -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Rewriting.IntrinsicTower
abbrev syntax₂ := rules P.partitions.newPos
abbrev syntax₃ := Rewriting.IntrinsicTower.volume
  (C := stageTwo P.partitions.newPos) P.partitions.newAdm
abbrev C := P.partitions.model

variable {x y : P.C.graph.Obj}

def pack₂ (a : P.C.Two x y) : (cells 3 2).obj P.H := P.fromPlane (classify₂ a)
def pack₃ (a : P.C.Top x y) : (cells 3 3).obj P.T := P.toVolume (classify₃ a)

theorem pack₂_read (a : (cells 3 2).obj P.H) :
    P.pack₂ (P.planar a).principal = a := by
  have e := classify₂_spec (P.planar a).principal
  have h : classify₂ (P.planar a).principal = P.planar a :=
    Based.same (Label.globe_ext e.1) 0 (Nat.zero_le _) e.2.1
  exact (congrArg P.fromPlane h).trans (P.back_planar a)

theorem pack₃_read (a : (cells 3 3).obj P.T) :
    P.pack₃ (P.spatial a).principal = a := by
  have e := classify₃_spec (P.spatial a).principal
  have h : classify₃ (P.spatial a).principal = P.spatial a :=
    Based.same (Sheet.globe_ext e.1) 0 (Nat.zero_le _) e.2.1
  exact (congrArg P.toVolume h).trans (P.back_spatial a)

theorem read_pack₂ (a : P.C.Two x y) :
    (P.planar (P.pack₂ a)).principal.val = a.val ∧
    (P.planar (P.pack₂ a)).src = x ∧ (P.planar (P.pack₂ a)).dst = y := by
  unfold pack₂
  rw [P.planar_back]
  exact classify₂_spec a

theorem read_pack₃ (a : P.C.Top x y) :
    (P.spatial (P.pack₃ a)).principal.val = a.val ∧
    (P.spatial (P.pack₃ a)).src = x ∧ (P.spatial (P.pack₃ a)).dst = y := by
  unfold pack₃
  rw [P.spatial_back]
  exact classify₃_spec a

theorem pack₂_inj : Function.Injective (P.pack₂ (x := x) (y := y)) := by
  intro a b h
  exact Subtype.ext ((P.read_pack₂ a).1.symm.trans
    ((congrArg (fun t => (P.planar t).principal.val) h).trans (P.read_pack₂ b).1))

theorem pack₃_inj : Function.Injective (P.pack₃ (x := x) (y := y)) := by
  intro a b h
  exact Subtype.ext ((P.read_pack₃ a).1.symm.trans
    ((congrArg (fun t => (P.spatial t).principal.val) h).trans (P.read_pack₃ b).1))

open Rewriting (Path Path3 Cell Cell3 Exchange Exchange3)

def realize₂ (p : Path P.syntax₂) (h : P.C.graph.Walk x p.src y) :=
  P.pack₂ (x := x) (y := y) ⟨Cell.ofPath p,h⟩

def realize₃ (p : Path3 P.syntax₃) (h : P.C.graph.Walk x p.src.src y) :=
  P.pack₃ (P.C.readPath p h)

theorem represented₂ (a : (cells 3 2).obj P.H) :
    ∃ p h, P.realize₂ (x := (P.planar a).src) (y := (P.planar a).dst) p h = a := by
  obtain ⟨p,e⟩ := (P.planar a).principal.val.rep
  have h := (P.planar a).principal.property
  rw [e] at h
  exact ⟨p,h,(congrArg P.pack₂ (Subtype.ext e.symm)).trans (P.pack₂_read a)⟩

theorem represented₃ (a : (cells 3 3).obj P.T) :
    ∃ p h, P.realize₃ (x := (P.spatial a).src) (y := (P.spatial a).dst) p h = a := by
  obtain ⟨p,h,e⟩ := (P.C.lemma_3_1 _ _).1 (P.spatial a).principal
  exact ⟨p,h,(congrArg P.pack₃ e).trans (P.pack₃_read a)⟩

theorem lemma_2_1 (p q : Path P.syntax₂) (u : P.C.graph.Walk x p.src y)
    (v : P.C.graph.Walk x q.src y) :
    P.realize₂ p u = P.realize₂ q v ↔ p.src = q.src ∧ Exchange p.steps q.steps :=
  ⟨fun e => Cell.eq.mp (congrArg Subtype.val (P.pack₂_inj e)),
    fun h => congrArg P.pack₂ (Subtype.ext (Cell.eq.mpr h))⟩

theorem lemma_3_1 (p q : Path3 P.syntax₃) (u : P.C.graph.Walk x p.src.src y)
    (v : P.C.graph.Walk x q.src.src y) :
    P.realize₃ p u = P.realize₃ q v ↔ p.src = q.src ∧ Exchange3 p.steps q.steps :=
  by
    rw [← (P.C.lemma_3_1 x y).2.1 p q u v]
    exact ⟨fun e => P.pack₃_inj e,congrArg P.pack₃⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
