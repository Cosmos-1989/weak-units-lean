module
public import WeakUnits.IntervalPrismLift

@[expose] public section

/-! # Transposing the marking condition and the initial face of an interval -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T} {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

theorem switch {x : Z.pt edge 0} (h : Weak Z x) (a : Delta 1 1) :
    Weak Z (Z.res (op a) (Delta.ident 0) x) := by
  obtain ⟨y,d⟩ := h
  exact ⟨y,(congrArg (pcRes Z (op a)) d).trans
    (congrArg (cls Z) (Z.comp (op a) (op (Delta.drop 1)) (Delta.ident 0) (Delta.ident 0) y))⟩

theorem Good.lands {w : Hom (Prism m T) Z} (e : Good w) : Lands (part Z 1) (curry w) := by
  rintro p k ⟨u,x⟩ a i j
  let y := T.res (p := ()) (q := ()) () (Delta.point j) x
  have l := switch (e (u.app i) y) a
  have t := w.nat (op a) (Delta.ident 0) (Delta.ident 1,stay (u.app i),y)
  have q : Weak Z (w.app (a,stay (u.app i),y)) :=
    (congrArg (Weak Z) (t.symm.trans
      (congrArg (fun v => w.app (p := edge) (k := 0) (a,stay (u.app i),v)) (T.ident y)))).mp l
  exact q

def prism (a : Hom T (layer (strings Z 1) m)) : Hom (Prism m T) Z :=
  uncurry ((Rows.realize a).comp (incl (part Z 1)))

theorem good_prism (a : Hom T (layer (strings Z 1) m)) : Good (prism a) := by
  intro i x
  have h := (a.app x).property (Delta.ident 1) i 0
  unfold means at h
  rw [show Delta.point (0 : Fin 1) = Delta.ident 0 from Delta.ext fun _ => by omega] at h
  exact h

abbrev ev (Z : Space.{1} 1) (m : Nat) := Rows.level (point Z (n := 1) 0) m

theorem base_eq {a : Hom V.obj (layer (strings Z 1) m)} {b : Hom T (layer Z m)}
    (e : a.comp (ev Z m) = (incl V).comp b) (u : Delta n m) (x : V.obj.pt () k) :
    (Rows.realize b).app (p := key n) (k := k) (u,x.val) =
      (prism a).app (p := key n) (k := k) (atTime 0 n,u,x) :=
  (congrArg (act Z u).app (app_eq e x).symm).trans
    ((point Z (n := 1) 0).nat (op u) (Delta.ident k) (a.app x)).symm

end Tile

end MG

end
end WeakUnits.Rezk.Kan
