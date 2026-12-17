module
public import WeakUnits.FillGaps
public import WeakUnits.FullReflector

@[expose] public section

/-! # The hull of a rectangle and unique factorization through every containing interval -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

abbrev Chart (F : Index V W) (S : Shape C) := Slice (next F) S
variable {a b c : Chart F S}

def consecutive (a : Chart F S) : Prop := Inert (Hom.outer a.arrow)

noncomputable def hull (a : Chart F S) : Chart F S :=
  ⟨((Hom.outer a.arrow).span,a.src.2),(fill a.arrow a.pos).choose,(fill a.arrow a.pos).choose_spec.1⟩

theorem hull_outer (a : Chart F S) : Hom.outer (hull a).arrow = cover (Hom.outer a.arrow) :=
  (fill a.arrow a.pos).choose_spec.2.1

theorem solid (a : Chart F S) : consecutive (hull a) :=
  (congrArg Inert (hull_outer a)).mpr (inert_cover (Hom.outer a.arrow))

noncomputable def join (a : Chart F S) : Slice.To a (hull a) where
  leg := ((Hom.outer a.arrow).norm,D.unit a.src.2)
  mem := ⟨norm_inc a.pos.1,V.unit _⟩
  comm := by
    change mul (uniform (Hom.outer a.arrow).norm (F.map (D.unit a.src.2))) (hull a).arrow = _
    rw [F.ident]
    exact (fill a.arrow a.pos).choose_spec.2.2

theorem inside {a b : Chart F S} (u : consecutive b) (f : Slice.To a b) :
    ∃ d : Arrow (hull a).src.1 b.src.1, Inert d ∧
      (Hom.outer a.arrow).norm.comp d = f.leg.1 ∧
      d.comp (Hom.outer b.arrow) = Hom.outer (hull a).arrow := by
  have e : f.leg.1.comp (Hom.outer b.arrow) =
      (Hom.outer a.arrow).norm.comp (Hom.outer (hull a).arrow) := by
    rw [hull_outer]
    exact (congrArg Hom.outer f.comm).trans (Hom.outer a.arrow).factor.symm
  obtain ⟨d,l,r⟩ := Support.Ordinal.lift
    ⟨(Hom.outer a.arrow).norm_first,(Hom.outer a.arrow).norm_last⟩ u e
  exact ⟨d,inert_cancel u (r.symm ▸ solid a),l,r⟩

theorem triangle {a b : Chart F S} (u : consecutive b) (f : Slice.To a b)
    {d : Arrow (hull a).src.1 b.src.1} (v : Inert d)
    (j : (Hom.outer a.arrow).norm.comp d = f.leg.1) :
    mul (uniform d (F.map f.leg.2)) b.arrow = (hull a).arrow := by
  let t := (Hom.outer a.arrow).norm
  apply rigid (a := t) ⟨(Hom.outer a.arrow).norm_first,(Hom.outer a.arrow).norm_last⟩
    (inert_mul v u) (solid a)
  erw [← Theta.assoc,← block_mul,C.left]
  change t.comp d = _ at j
  erw [j]
  exact f.comm.trans (fill a.arrow a.pos).choose_spec.2.2.symm

end Rect
end Positive
end WeakUnits.Theta
