module
public import WeakUnits.PathTransport

@[expose] public section

/-! # Two compatible paths from the meet of a vertex and the identity simplex -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Transport
open Track PathObject
variable {p : Map X Y} {i j : Fin 2}

def vertex (u : Arrow m n) (b : Fin (m+1)) : Fin (n+1) :=
  ⟨_,Nat.lt_succ_of_le (u.bound b.val (Nat.le_of_lt_succ b.isLt))⟩

def traceAt (b : Fin (n+1)) (r : Bool) (t : Arrow m 1) (a : Arrow m n) : Arrow m n where
  atV i h := if t.atV i h = 0 then min b.val (a.atV i h) else if r then a.atV i h else b.val
  bound i h := by have := a.bound i h; split <;> (try split) <;> omega
  mono i j h l w := by
    have := a.mono i j h l w
    have := t.mono i j h l w
    cases r <;> simp <;> split <;> split <;> omega

def link (v : Y.obj n) (b : Fin (n+1)) (r : Bool) : (path Y).obj n where
  app w := Y.act (traceAt b r w.1 w.2) v
  natural u t := (Y.comp u (traceAt b r t.1 t.2) v).symm

theorem first (v : Y.obj n) (b : Fin (n+1)) :
    (ev Y 1).app (link v b false) = Y.constant (Y.act (Arrow.pick b) v) n :=
  (Y.comp (Arrow.drop n) (Arrow.pick b) v).symm

theorem middle (v : Y.obj n) (b : Fin (n+1)) :
    (ev Y 0).app (link v b false) = (ev Y 0).app (link v b true) := rfl

theorem last (v : Y.obj n) (b : Fin (n+1)) : (ev Y 1).app (link v b true) = v :=
  Y.ident v

theorem trace_comp (u : Arrow m n) (b : Fin (m+1)) (r : Bool) (t : Arrow k 1) (a : Arrow k m) :
    traceAt (vertex u b) r t (a.comp u) = (traceAt b r t a).comp u := by
  apply Arrow.ext
  intro i hi
  simp only [traceAt,Arrow.comp,vertex]
  split
  · rcases Nat.le_total b.val (a.atV i hi) with h|h
    · simp only [Nat.min_eq_left h,Nat.min_eq_left (u.mono _ _ _ _ h)]
    simp only [Nat.min_eq_right h,Nat.min_eq_right (u.mono _ _ _ _ h)]
  cases r <;> rfl

theorem link_natural (u : Arrow m n) (v : Y.obj n) (b : Fin (m+1)) (r : Bool) :
    (path Y).act u (link v (vertex u b) r) = link (Y.act u v) b r := by
  apply Map.ext
  intro k t
  exact (congrArg (fun a => Y.act a v) (trace_comp u b r t.1 t.2)).trans (Y.comp _ _ _).symm

end Transport
end WeakUnits.Pasting
