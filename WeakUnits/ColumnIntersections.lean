module
public import WeakUnits.OverlappingProbes
public import WeakUnits.RectangularUnit

@[expose] public section

/-! # The overlaps of two columns on the positive wreath site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Probes.Spine
open Boundary
open Pasting.Over.Fields (Record)
variable {S B : Shape C} {E : Space W.step}

theorem column_mono (j : Fin S.len) {f g : Hom B (susp (S.slot j))}
    (e : mul f (column S j) = mul g (column S j)) : f = g := by
  refine Hom.ext (Arrow.ext fun i h => ?_) ?_
  · exact Nat.add_left_cancel (congrArg (fun p : Hom B S => p.outer.atV i h) e)
  intro i l a b
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have c : Cross (column S j).outer (0 : Fin 1) j := hit_edge _ _
  have d : (mul f (column S j)).inner i j (compose_cross a c) =
      (mul g (column S j)).inner i j (compose_cross b c) := by
    have ext {u v : Hom B S} (w : u = v) (p : Cross u.outer i j) (q : Cross v.outer i j) :
        u.inner i j p = v.inner i j q := by subst v; rfl
    exact ext e _ _
  exact (C.right _).symm.trans (((component f (column S j) i (0 : Fin 1) j a c _).symm).trans
    (d.trans ((component g (column S j) i (0 : Fin 1) j b c _).trans (C.right _))))

theorem empty (h : B.len = 0) : B = pt C := by
  obtain ⟨m,q⟩ := B
  change m = 0 at h
  subst m
  exact congrArg (fun f => Shape.mk 0 f) (funext fun i => Fin.elim0 i)

theorem no_positive (f : Hom B (pt C)) (l : Increasing f.outer) (h : 0 < B.len) : False := by
  obtain ⟨j,_⟩ := l.hits ⟨0,h⟩
  exact Fin.elim0 j

theorem first_zero {t : C.Obj} (f : Hom B (susp t)) (l : Increasing f.outer) (h : 0 < B.len) :
    f.outer.first = 0 := by
  obtain ⟨j,u,_⟩ := l.hits ⟨0,h⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Nat.eq_zero_of_le_zero u

theorem same_column {i j : Fin S.len} {f : Hom B (susp (S.slot i))}
    {g : Hom B (susp (S.slot j))} (l : Increasing f.outer) (r : Increasing g.outer)
    (h : 0 < B.len) (e : mul f (column S i) = mul g (column S j)) : i = j := by
  have d : i.val + f.outer.first = j.val + g.outer.first :=
    congrArg (fun p : Hom B S => p.outer.first) e
  rw [first_zero f l h,first_zero g r h] at d
  exact Fin.ext d

end Probes.Spine
end

end Positive
end WeakUnits.Theta
