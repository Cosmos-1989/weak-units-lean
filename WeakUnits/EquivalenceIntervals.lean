module
public import WeakUnits.MarkedStrings

@[expose] public section

/-! # Homotopy along a horizontal interval of equivalences -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
variable {A : Space.{u} 1} {Z : Space.{w} 1}

abbrev part (Z : Space.{w} 1) (n : Nat) : Part (power (block hor n) Z) where
  has x := Marked x
  stable i s _ h := (arrows Z).stable (join (Delta.ident n) i) s h

abbrev strings (Z : Space.{w} 1) (n : Nat) := (part Z n).obj
abbrev embed (Z : Space.{w} 1) (n : Nat) : Hom Z (strings Z n) :=
  Rows.level (constant Z) n

def Intervals (Z : Space.{w} 1) := Invertible (embed Z 1)

def point (Z : Space.{w} 1) (i : Fin (n+1)) : Hom (strings Z n) Z where
  app {p k} x := x.val.app ((Delta.drop _).comp (Delta.point i),Op.ident p,Delta.ident k)
  nat b s x := x.val.nat b s ((Delta.drop _).comp (Delta.point i),Op.ident _,Delta.ident _)

theorem point_embed (Z : Space.{w} 1) (i : Fin (n+1)) :
    (embed Z n).comp (point Z i) = Hom.id Z := Hom.ext fun x => Z.ident x

theorem Intervals.path (h : Intervals Z) :
    Homotopic (point Z (n := 1) 0) (point Z 1) := by
  obtain ⟨s,_,r⟩ := h
  have e (i : Fin 2) : Homotopic (point Z (n := 1) i) s := by
    have t : Homotopic (point Z i) (s.comp ((embed Z 1).comp (point Z i))) := r.post (point Z i)
    rw [point_embed] at t
    exact t
  exact (e 0).trans (e 1).symm

def endAt (f : Hom (prod (block hor 1) A) Z) (i : Fin 2) : Hom A Z :=
  let j : Hom A (prod (block hor 1) A) :=
    ⟨fun x => (atTime i _,x),fun _ _ _ => rfl⟩
  j.comp f

theorem change (h : Intervals Z) (f : Hom (prod (block hor 1) A) Z)
    (e : ∀ (x : A.pt obj 0) (d : Delta 1 1),
      Weak Z (f.app (d,A.res (Delta.drop 1,()) (Delta.ident 0) x))) :
    Homotopic (endAt f 0) (endAt f 1) := by
  have k : Lands (part Z 1) (curry f) := by
    intro p m x d i j
    have t := e (A.res (p := obj) (Delta.point i,()) (Delta.point j) x) d
    have v := A.comp (p := edge) (q := obj) (Delta.drop 1,()) (Delta.point i,())
      (Delta.ident 0) (Delta.point j) x
    exact (congrArg (fun y => Weak Z (f.app (d,y))) v).mp t
  let b := land (curry f) k
  have u (i : Fin 2) : b.comp (point Z i) = endAt f i :=
    Hom.ext fun x => congrArg (fun y => f.app (atTime i _,y)) (A.ident x)
  rw [← u,← u]
  exact h.path.pre b

end MG

end
end WeakUnits.Rezk.Kan
