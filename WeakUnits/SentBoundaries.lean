module
public import WeakUnits.BoundaryBijection

@[expose] public section

/-! # Following the same prescribed boundary through a morphism -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Theta.Positive.Rect.Tuple (send induced)
variable {S : Pre (grid m)} {A : Space.{0} m}

structure GridImage (V : Pre (grid n)) (S : Pre (grid m)) where
  target : Pre (grid m)
  boxes : Boxes V m target
  map : Transform S target

def gridImage (q : Transform U V) : ∀ {m} {S : Pre (grid m)},
    Boxes U m S → GridImage V S
  | _, _, .root => ⟨_,.root,q⟩
  | _, _, .step b z =>
    let w := gridImage q b
    ⟨_,.step w.boxes (send w.map z),induced w.map z⟩

def gridAction (q : Transform U V) (b : OnGrid U m) : OnGrid V m :=
  ⟨_,(gridImage q b.2).boxes⟩

structure SetImage (Y : Space.{0} n) (A : Space.{0} m) where
  target : Space.{0} m
  homs : Homs Y m target
  map : Hom A target

def setImage (f : Hom X Y) : ∀ {m} {A : Space.{0} m},
    Homs X m A → SetImage Y A
  | _, _, .root => ⟨_,.root,f⟩
  | _, _, .step h a =>
    let w := setImage f h
    ⟨_,.step w.homs (fun i => w.map.app (a i)),fibreNat w.map a⟩

def setAction (f : Hom X Y) (h : OnSets X m) : OnSets Y m :=
  ⟨_,(setImage f h.2).homs⟩

theorem OverMap.action {B : Space.{0} m} {h : Homs X m A} {i : Homs Y m B}
    {f : Hom X Y} {g : Hom A B} (v : OverMap f h i g) :
    (setImage f h).target = B ∧ HEq (setImage f h).homs i ∧ HEq (setImage f h).map g := by
  induction v with
  | root => exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  | @step _ _ _ _ _ _ _ a b e ih =>
    subst b
    obtain ⟨rfl,t,s⟩ := ih
    cases eq_of_heq t
    cases eq_of_heq s
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩

variable {p : Link U X} {r : Link V Y} {q : Transform U V} {f : Hom X Y}
    (s : Arrow p r q f)

include s in
theorem Arrow.over_grid (b : Boxes U m S) :
    Nonempty (Joint p r f b (gridImage q b).boxes (gridImage q b).map) := by
  induction b with
  | root => exact ⟨s.joint⟩
  | step b z ih =>
    obtain ⟨d⟩ := ih
    exact d.next (z := z) rfl

end
end WeakUnits.Tamsamani.Fibres
