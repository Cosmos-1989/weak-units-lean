module
public import WeakUnits.VerticalCellTests

@[expose] public section

/-! # Transport of relative lifting along a path in the base -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{0} n} {X : Space.{v} n} {Y : Space.{w} n} {R : Space.{0} n}
    {f : Hom X Y} {P : Condition B X}

def Over (f : Hom X Y) (b : Hom B Y) : Prop :=
  ∀ (U : Part B) (a : Hom U.obj X), a.comp f = (incl U).comp b →
    ∃ s : Hom B X, (incl U).comp s = a ∧ s.comp f = b

namespace Over
variable {b c : Hom B Y}

theorem edge (d : FibreMap f) (h : Hom (cylinder B) Y) (i j : Fin 2)
    (e : Over f (evaluate h j)) : Over f (evaluate h i) := by
  intro U a g
  let path := (prodMap (Hom.id (time n)) (incl U)).comp h
  let v : Data U.obj f i := ⟨a,path,g⟩
  obtain ⟨w,l,r⟩ := v.plain d
  obtain ⟨s,t,m⟩ := e U (evaluate w j) (congrArg (Hom.comp (atEnd j U.obj)) r)
  let q : Data B f j := ⟨s,h,m⟩
  obtain ⟨z,⟨_,p⟩,u⟩ := q.lift d (S := U) w ⟨t.symm,r⟩
  exact ⟨evaluate z i,(congrArg (Hom.comp (atEnd i U.obj)) u).trans l,
    congrArg (Hom.comp (atEnd i B)) p⟩

theorem path (d : FibreMap f) (h : Homotopic b c) : Over f b ↔ Over f c := by
  induction h with
  | refl => exact Iff.rfl
  | edge t => exact ⟨edge d t 1 0,edge d t 0 1⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem deformation {D : Space.{z} n} {g : Hom Y D} (d : FibreMap f) (e : FibreMap g)
    {q : Hom B D} (h : Homotopic (b.comp g) q)
    (t : ∀ a : Hom B Y, a.comp g = q → Over f a) : Over f b := by
  obtain ⟨w,l,r⟩ := e.moves h b rfl
  exact (path d r).mpr (t w l)
end Over

end
end WeakUnits.Rezk.Kan
