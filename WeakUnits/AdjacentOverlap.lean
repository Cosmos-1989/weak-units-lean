module
public import WeakUnits.AdjacentFaces

@[expose] public section

/-! # Agreement of the two readings of every intersection in the spine -/

namespace WeakUnits.Theta.Positive.Rect
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full (rows Regular)
open Prolong (Segal graph read)
noncomputable section
variable {C : Cat} {a b m n : Nat} {Y : Pre (delta C)}
namespace Tests

open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
namespace Spine

variable {s t r : C.Obj}

abbrev StringAt (Y : Pre (delta C)) (a : Nat) (t : C.Obj) (n : Nat) :=
  (graph (rows Y) a t).Entry n

def readPiece (z : StringAt Y a t n) : (p : Piece a) → (Y.obj (p.len,t)).obj n
  | .vertex i => z.vertex i
  | .edge j => z.column j

theorem incidence (z : StringAt Y a t n) (p : Piece a) (i : Fin (p.len+1)) :
    (Y.act (x := (0,t)) (y := (p.len,t)) (Arrow.pick i,C.unit t)).app (readPiece z p) =
      z.vertex (atVertex p.code i) := by
  cases p with
  | vertex j =>
    have e : i = 0 := Fin.ext (show i.val = 0 by have : i.val < 1 := i.isLt; omega)
    subst i
    exact (congrArg (fun v => (Y.act (x := (0,t)) (y := (0,t)) (v,C.unit t)).app (z.vertex j))
      Arrow.zero).trans (Y.ident (x := (0,t)) (z.vertex j))
  | edge j =>
    have h : i = 0 ∨ i = 1 := by
      have h : i.val < 2 := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with l|l
      · exact .inl (Fin.ext l)
      exact .inr (Fin.ext l)
    rcases h with rfl|rfl
    · exact z.left j
    exact z.right j

def value (z : StringAt Y a t n) (p : Piece a) (u : Arrow b p.len) (f : C.hom s t) :
    (Y.obj (b,s)).obj n :=
  (Y.act (x := (b,s)) (y := (p.len,t)) (u,f)).app (readPiece z p)

theorem point_value (z : StringAt Y a t n) {p : Piece a} (u : Arrow b p.len)
    (f : C.hom s t) {i : Fin (a+1)}
    (e : u.comp p.code = (Arrow.drop b).comp (Arrow.pick i)) :
    value z p u f = (Y.act (x := (b,s)) (y := (0,t)) (Arrow.drop b,f)).app (z.vertex i) := by
  obtain ⟨j,rfl,rfl⟩ := Piece.point e
  rw [← incidence z p j]
  refine Eq.symm ((Y.comp (x := (b,s)) (y := (0,t)) (z := (p.len,t))
    (Arrow.drop b,f) (Arrow.pick j,C.unit t) _).trans ?_)
  exact congrArg (fun g => (Y.act (x := (b,s)) (y := (p.len,t)) g).app (readPiece z p))
    (Prod.ext rfl (C.right f))

theorem agree (z : StringAt Y a t n) {p q : Piece a} (u : Arrow b p.len) (v : Arrow b q.len)
    (f : C.hom s t) (e : u.comp p.code = v.comp q.code) :
    value z p u f = value z q v f := by
  by_cases d : p = q
  · subst q
    rw [p.cancel e]
  obtain ⟨i,h⟩ := Piece.overlap u v e d
  exact (point_value z u f h).trans (point_value z v f (e.symm.trans h)).symm

def part (a : Nat) (t : C.Obj) : Part (yo (C := delta C) (a,t)) where
  has {x} u := ∃ p : Piece a, ∃ v : Arrow x.1 p.len, v.comp p.code = u.1
  stable := by
    rintro _ _ f _ ⟨p,v,e⟩
    exact ⟨p,f.1.comp v,congrArg (fun w => f.1.comp w) e⟩

def probe (t : C.Obj) (p : Piece a) : (delta C).hom (p.len,t) (a,t) :=
  (p.code,C.unit t)

theorem membership (t : C.Obj) (p : Piece a) :
    (part a t).has (x := (p.len,t)) (probe t p) :=
  ⟨p,Arrow.ident _,rfl⟩

end Spine
end Tests
end
end WeakUnits.Theta.Positive.Rect
