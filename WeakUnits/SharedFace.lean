module
public import WeakUnits.FaceRetractions

@[expose] public section

/-! # A common missing face is a levelwise deformation equivalence over a horizontal horn -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

namespace JointHorn
open MG.Inner (horn)
open MG.Pin (Miss)
variable {i j t : Fin (n+1)}

def axis (n : Nat) : Space.{1} 0 where
  pt _ k := ULift.{1} (Delta k n)
  res _ s y := ⟨s.comp y.down⟩
  ident _ := rfl
  comp _ _ _ _ _ := rfl

abbrev strip (i : Fin (n+1)) : Space.{1} 1 := prod (horn i).obj (vert 1 (axis n))

def Common (i : Fin (n+1)) (a : Delta m n) (b : Delta k n) :=
  ∃ j, j ≠ i ∧ Miss a j.val ∧ Miss b j.val

theorem Common.pre {a : Delta m n} {b : Delta k n} (w : Common i a b)
    (d : Delta l m) (s : Delta r k) : Common i (d.comp a) (s.comp b) := by
  obtain ⟨j,g,u,v⟩ := w
  exact ⟨j,g,fun x => u (d.app x),fun x => v (s.app x)⟩

def shared (i : Fin (n+1)) : Part (strip i) where
  has x := Common i x.1.val x.2.down
  stable d s _ w := Common.pre w d.1 s

theorem move_inside {a : Delta m n} {b : Delta k n} (w : Common i a b)
    (out : Bool) (s : Delta k 1) : Common i a (Horns.move out i s b) := by
  obtain ⟨j,g,u,v⟩ := w
  refine ⟨j,g,u,?_⟩
  intro x
  change (Horns.position out i (s.app x) (b.app x)).val ≠ j.val
  have e := v x
  unfold Horns.position
  repeat' split
  all_goals omega

def useApex (i : Fin (n+1)) (m : Nat) :
    Hom (layer (strip i) m) (layer (shared i).obj m) where
  app {_ k} x := ⟨(x.1,⟨(Delta.drop k).comp (Delta.point i)⟩),by
    obtain ⟨j,g,u⟩ := x.1.property
    exact ⟨j,g,u,fun _ => fun e => g (Fin.ext e.symm)⟩⟩
  nat _ _ _ := rfl

def big (i : Fin (n+1)) (m : Nat) (out : Bool) :
    Hom (cylinder (layer (strip i) m)) (layer (strip i) m) where
  app x := (x.2.1,⟨Horns.move out i x.1 x.2.2.down⟩)
  nat _ _ _ := rfl

def small (i : Fin (n+1)) (m : Nat) (out : Bool) :
    Hom (cylinder (layer (shared i).obj m)) (layer (shared i).obj m) where
  app x := ⟨(x.2.val.1,⟨Horns.move out i x.1 x.2.val.2.down⟩),move_inside x.2.property out x.1⟩
  nat _ _ _ := rfl

theorem shrink (i : Fin (n+1)) (m : Nat) :
    Invertible (Rows.level (incl (shared i)) m) :=
  ⟨useApex i m, (Homotopic.edge (small i m true)).symm.trans (.edge (small i m false)),
    (Homotopic.edge (big i m true)).symm.trans (.edge (big i m false))⟩

theorem open_strip {X : Space.{1} 1} (d : Fibrant X) (i : Fin (n+1)) :
    Extends (shared i) X := layerwise_extend _ (shrink i) d

end JointHorn
end Embedding
end
end WeakUnits.Rezk.Kan
