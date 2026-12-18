module
public import WeakUnits.PrismGluing

@[expose] public section

/-! # Lifting marked prism labels relative to any vertical subobject -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

namespace Tile
variable (P : Tile S j) {f : Hom A S} {t : Arrow A.len 1}

theorem joint {x y : (stage T S j).obj n} (e : (skip T S j).app x = (skip T S j).app y)
    (r : (P.part T).app x = (P.part T).app y) : x = y := by
  apply Label.ext
  intro A f t a
  by_cases d : Above (j+1) f t
  · exact congrArg (fun z : Label T S (j+1) n => z.val f t d) e
  let g := P.decode a (cover d)
  have l : mul g P.proj = f := P.first a (cover d)
  have h : g.outer.comp P.tick = t := P.second a (cover d)
  exact (x.congr (a := P.above.pre g) (b := a) l h).symm.trans
    ((x.natural _ _ P.above g).trans ((congrArg (T.act g).app (congrArg Subtype.val r)).trans
      ((y.natural _ _ P.above g).symm.trans (y.congr l h))))

theorem part_glue (x : Label T S (j+1) n) (v : (P.domain T).obj n)
    (e : (P.edge T).app v = (diag T S j).app x) :
    (P.part T).app (P.glue x v e) = v := by
  have z : P.decode P.above P.left = Theta.unit P.obj :=
    P.unique ((P.first _ _).trans (Theta.left _).symm) (P.second _ _)
  exact Subtype.ext ((P.added x v e P.above P.left).trans
    ((congrArg (fun f => (T.act f).app v.val) z).trans (T.ident _)))

theorem skip_glue (x : Label T S (j+1) n) (v : (P.domain T).obj n)
    (e : (P.edge T).app v = (diag T S j).app x) :
    (skip T S j).app (P.glue x v e) = x := Label.ext fun _ _ d => P.old x v d

theorem step (P : Tile S j) (k : Adequate T) (t : InjectiveFibrant T) :
    TrivialFibration (skip T S j) := by
  intro K U V u a b e
  have i : (a.post (P.part T)).post (P.edge T) = (b.post (diag T S j)).restr u :=
    Pasting.PartialMap.ext fun x h => (P.square (a.val x h)).trans
      (congrArg (diag T S j).app (Pasting.val_eq e x h))
  obtain ⟨v,l,r⟩ := P.face_lifts k t u _ _ i
  let g {n} (x : K.obj n) (h : V.has x) := P.glue (b.val x h) (v.val x h) (Pasting.val_eq r x h)
  have z {n} (x : K.obj n) (h : V.has x) : (skip T S j).app (g x h) = b.val x h :=
    P.skip_glue _ _ _
  have w {n} (x : K.obj n) (h : V.has x) : (P.part T).app (g x h) = v.val x h :=
    P.part_glue _ _ _
  refine ⟨⟨g,?_⟩,Pasting.PartialMap.ext fun x h => P.joint
    ((z _ _).trans (Pasting.val_eq e x h).symm) ((w _ _).trans (Pasting.val_eq l x h)),
    Pasting.PartialMap.ext z⟩
  intro m n f x h
  refine P.joint ?_ ?_
  · exact (z _ _).trans ((b.natural f x h).trans
      (congrArg ((stage T S (j+1)).act f) (z _ _).symm))
  exact (w _ _).trans ((v.natural f x h).trans (congrArg ((P.domain T).act f) (w _ _).symm))

end Tile

theorem projection (k : Adequate T) (t : InjectiveFibrant T) (S : Shape C) (v : j ≤ S.len+1) :
    TrivialFibration (floor T S j) := by
  suffices ∀ m i, i+m = S.len+1 → TrivialFibration (floor T S i) from
    fun {_ _ _} u => this (S.len+1-j) j (by omega) u
  intro m
  induction m with
  | zero =>
    intro i e
    obtain rfl : i = S.len+1 := e
    exact (last T S).trivial
  | succ m ih =>
    intro i e K U V u
    exact Pasting.TrivialFibration.seq ((tile S (show i ≤ S.len by omega)).step k t)
      (ih (i+1) (by omega)) u

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
