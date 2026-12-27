module
public import WeakUnits.ContractibleStrings

@[expose] public section

/-! # Transport of parameterized maps between the two diagonals -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
variable {Z : Space.{1} 1} {T : Space.{u} 2}

theorem reduce_path (d : Axis) {f g : Hom T (resolution d Z)} (e : Homotopic f g) :
    Homotopic (reduce d f) (reduce d g) := by
  induction e with
  | edge h => exact .edge (A := face d T) (reduce d h)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem extend_path (d : Axis) {f g : Hom (face d T) Z} (e : Homotopic f g) :
    Homotopic (extend d f) (extend d g) := by
  induction e with
  | edge h => exact .edge (extend d (T := cylinder T) h)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

structure Comparison (Z : Space.{1} 1) where
  hom : Hom (resolution ver Z) (horizontal Z)
  eq : (insert ver Z).comp hom = constant Z
  inverse : Invertible hom

def comparison (d : Fibrant Z) (h : Intervals Z) : Comparison Z :=
  let j := resolution_equivalence d h
  ⟨j.choose,j.choose_spec.1,j.choose_spec.2⟩

namespace Comparison
variable (c : Comparison Z)

def across (a : Hom (face ver T) Z) : Hom (face hor T) Z :=
  reduce hor (((extend ver a).comp c.hom).comp (incl (arrows Z)))

theorem post_reflect {A : Space.{u} 2} {a b : Hom A (resolution ver Z)}
    (h : Homotopic (a.comp c.hom) (b.comp c.hom)) : Homotopic a b := by
  obtain ⟨s,l,_⟩ := c.inverse
  exact (l.pre a).trans ((h.post s).trans (l.pre b).symm)

theorem reflect {a b : Hom (face ver T) Z} (h : Homotopic (c.across a) (c.across b)) :
    Homotopic a b := by
  have e := extend_path hor h
  unfold across at e
  rw [extend_reduce,extend_reduce] at e
  have t := reduce_path ver (c.post_reflect (a := extend ver a) (b := extend ver b)
    (Closed.reflect (closed Z) e))
  rw [reduce_extend,reduce_extend] at t
  exact t

theorem lift (b : Hom (face hor T) Z) (k : Lands (arrows Z) (extend hor b)) :
    ∃ a : Hom (face ver T) Z, Homotopic (c.across a) b := by
  obtain ⟨s,_,r⟩ := c.inverse
  let y := land (extend hor b) k
  let x := y.comp s
  refine ⟨reduce ver x,?_⟩
  unfold across
  rw [extend_reduce]
  have h : Homotopic (reduce hor ((x.comp c.hom).comp (incl (arrows Z))))
      (reduce hor (extend hor b)) :=
    reduce_path hor ((r.pre y).symm.post (incl (arrows Z)))
  rw [reduce_extend] at h
  exact h
end Comparison

end MG

end
end WeakUnits.Rezk.Kan
