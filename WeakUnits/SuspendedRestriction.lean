module
public import WeakUnits.SuspendedInput

@[expose] public section

/-! # Normal forms for restriction into an arbitrary suspended shape -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace TwoPoints
noncomputable section
variable {P Q : Pre C} {R T U : Shape C} {i : Fin 2} {j : Fin R.len}

variable {f : Hom R (susp x)} {t : (P.obj x).obj n} {u v : Cell P R n}

theorem Reads.unique (p : Reads P f t u) (q : Reads P f t v) : u = v := by
  rcases p with ⟨i,rfl,rfl⟩|⟨j,a,rfl,rfl⟩
  · rcases q with ⟨k,h,rfl⟩|⟨l,c,h,_⟩
    · exact congrArg Cell.point (Fin.ext (congrArg (fun z => Hom.outer z |>.first) h.symm))
    exact (gate_ne _ _ _ h.symm).elim
  rcases q with ⟨k,h,_⟩|⟨l,c,h,rfl⟩
  · exact (gate_ne _ _ _ h).elim
  have m : Cross (mul (gate R j) (up a)).outer l (0 : Fin 1) := by rw [← h]; exact cut_at _
  obtain rfl : l = j := same_slot m (cut_at j)
  cases gate_unique h
  rfl

def read (P : Pre C) (f : Hom R (susp x)) (t : (P.obj x).obj n) := (reads f t).choose

theorem stop_read (i : Fin 2) (t : (P.obj x).obj n) :
    read P (stop R x i) t = .point i :=
  (reads _ _).choose_spec.unique (.inl ⟨_,rfl,rfl⟩)

theorem gate_read (a : C.hom (R.slot j) x) (t : (P.obj x).obj n) :
    read P (mul (gate R j) (up a)) t = .slot j ((P.act a).app t) :=
  (reads _ _).choose_spec.unique (.inr ⟨_,_,rfl,rfl⟩)

theorem strict_gate (j : Fin R.len) (t : (P.obj (R.slot j)).obj n) :
    read P (gate R j) t = .slot j t := by
  have h := gate_read (j := j) (C.unit _) t
  erw [up_unit,Theta.right,P.ident] at h
  exact h

theorem up_read (f : Hom R (susp x)) (a : C.hom x y) (t : (P.obj y).obj n) :
    read P (mul f (up a)) t = read P f ((P.act a).app t) := by
  rcases either f with ⟨i,rfl⟩|⟨j,b,rfl⟩
  · have e : mul (stop R x i) (up a) = stop R y i :=
      (assoc _ _ _).trans (congrArg (mul _) (point_one rfl))
    erw [e,stop_read,stop_read]
  erw [assoc,up_mul,gate_read,gate_read,P.comp]

def res (P : Pre C) (a : Hom R T) : Cell P T n → Cell P R n
  | .point i => .point i
  | .slot j t => read P (mul a (gate T j)) t

theorem read_res (a : Hom T R) (f : Hom R (susp x)) (t : (P.obj x).obj n) :
    res P a (read P f t) = read P (mul a f) t := by
  rcases either f with ⟨i,rfl⟩|⟨j,b,rfl⟩
  · have e : mul a (stop R x i) = stop T x i := before_vertex a _ _
    erw [e,stop_read,stop_read]
    rfl
  erw [gate_read,← assoc,up_read]
  rfl
end
end TwoPoints
end Positive
end WeakUnits.Theta
