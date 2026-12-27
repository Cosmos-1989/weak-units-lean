module
public import WeakUnits.DiagonalProjection

@[expose] public section

/-! # A contraction of each vertical degree of the coend projection -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

open Horns (position)

theorem position_map (out : Bool) (d : Delta k l) (i x : Fin (k+1)) (t : Fin 2) :
    position out (d.app i) t (d.app x) = d.app (position out i t x) := by
  by_cases e : t = 0
  · rw [position,position,ite_eq_left e,ite_eq_left e]
    by_cases h : x ≤ i
    · rw [ite_eq_left h,ite_eq_left (d.mono x i h)]
    rw [ite_eq_right h]
    split
    · rename_i a
      exact Fin.le_antisymm a (d.mono _ _ (by omega))
    rfl
  rw [position,position,ite_eq_right e,ite_eq_right e]
  cases out <;> rfl

theorem move_map (out : Bool) (d : Delta k l) (i : Fin (k+1)) (t : Delta n 1)
    (b : Delta n k) : Horns.move out (d.app i) t (b.comp d) = (Horns.move out i t b).comp d :=
  Delta.ext fun j => position_map out d i (b.app j) (t.app j)

def deform (out : Bool) (t : Delta n 1) : Cell K m n → Cell K m n :=
  Quot.lift (fun u : Pairing K m n =>
    cell u.simplex u.first (Horns.move out (u.first.app 0) t u.second)) (by
      rintro _ _ ⟨z,d,a,b⟩
      exact (slide z d a _).trans (congrArg (cell z (a.comp d)) (move_map out d _ _ _).symm))

def motion (K : Space.{u} 0) (m : Nat) (out : Bool) :
    Hom (cylinder (layer (spread K) m)) (layer (spread K) m) where
  app x := deform out x.1 x.2
  nat _ b x := by
    obtain ⟨t,y⟩ := x
    exact Quot.inductionOn y fun _ => rfl

def pin (K : Space.{u} 0) (m : Nat) :
    Hom (layer (sheet K) m) (layer (spread K) m) where
  app x := cell x (Delta.ident m) ((Delta.drop _).comp (Delta.point 0))
  nat _ _ x := congrArg (fun y => cell y (Delta.ident m) _) (K.ident x)

theorem now (K : Space.{u} 0) (m : Nat) :
    evaluate (motion K m true) 1 = Hom.id _ :=
  Hom.ext fun t => Quot.inductionOn t fun _ => rfl

theorem then_pin (K : Space.{u} 0) (m : Nat) :
    evaluate (motion K m false) 1 = (Rows.level (project K) m).comp (pin K m) :=
  Hom.ext fun t => Quot.inductionOn t fun x =>
    (slide x.simplex x.first (Delta.ident m) ((Delta.drop _).comp (Delta.point 0))).symm

theorem centre (K : Space.{u} 0) (m : Nat) :
    evaluate (motion K m true) 0 = evaluate (motion K m false) 0 :=
  Hom.ext fun t => Quot.inductionOn t fun _ => rfl

theorem rowwise (K : Space.{u} 0) (m : Nat) : Invertible (Rows.level (project K) m) := by
  refine ⟨pin K m,?_,?_⟩
  · rw [← then_pin,← now]
    exact (Homotopic.edge (motion K m true)).symm.trans
      (by rw [centre]; exact .edge (motion K m false))
  have d : (pin K m).comp (Rows.level (project K) m) = Hom.id _ := Hom.ext fun x => K.ident x
  rw [d]
  exact .refl _

theorem tested (T : Space.{1} 0) {Z : Space.{1} 1} (d : Fibrant Z) :
    Invertible (restrict (project T) Z) :=
  layerwise_restrict (rowwise T) d

end Embedding
end
end WeakUnits.Rezk.Kan
