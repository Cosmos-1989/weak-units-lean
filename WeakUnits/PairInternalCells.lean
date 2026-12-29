module
public import WeakUnits.InternalVertices

@[expose] public section

/-! # Products of globular cells constructed recursively inside the enrichment -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

structure Pairing (F : Family V) where
  pair : ∀ {X Y}, F.obj X → F.obj Y → F.obj (V.pair X Y)
  fst : ∀ {X Y} (s : F.obj X) (t : F.obj Y), F.map (V.fst X Y) (pair s t) = s
  snd : ∀ {X Y} (s : F.obj X) (t : F.obj Y), F.map (V.snd X Y) (pair s t) = t

def pairElements : Pairing elements where
  pair s t := (s,t)
  fst _ _ := rfl
  snd _ _ := rfl

def pairObjects (V : Cartesian) : Pairing (objects V) where
  pair s t := (s,t)
  fst _ _ := rfl
  snd _ _ := rfl

def Pairing.inside (p : Pairing F) : Pairing (Globes.inside F) where
  pair s t := ⟨(s.src,t.src),(s.dst,t.dst),p.pair s.term t.term⟩
  fst s t := congrArg (Slot.mk s.src s.dst) (p.fst s.term t.term)
  snd s t := congrArg (Slot.mk t.src t.dst) (p.snd s.term t.term)

def pairs : (n k : Nat) → Pairing (cells n k)
  | 0, _ => pairElements
  | n+1, 0 => pairObjects (strict n)
  | n+1, k+1 => (pairs n k).inside

variable (R : Reading D x F) (p : Pairing F)
include R p

theorem name_pair (s : F.obj X) (t : F.obj Y) :
    R.name (p.pair s t) = V.join (R.name s) (R.name t) := by
  apply V.detect
  · exact (R.natural_name _ _).symm.trans
      ((congrArg R.name (p.fst s t)).trans (V.first _ _).symm)
  exact (R.natural_name _ _).symm.trans
    ((congrArg R.name (p.snd s t)).trans (V.second _ _).symm)

theorem read_pair (a : V.Hom (D.shape x) X) (b : V.Hom (D.shape x) Y) :
    R.read (V.join a b) = p.pair (R.read a) (R.read b) := by
  have e := name_pair R p (R.read a) (R.read b)
  rw [R.name_read, R.name_read] at e
  rw [← e, R.read_name]

end
end WeakUnits.StrictTower.Globes
