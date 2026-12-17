module
public import WeakUnits.CoherentCone
public import WeakUnits.FullReflector

@[expose] public section

/-! # Homotopies of restriction maps induced by natural transformations -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Change
variable {F G : Fun K J} (s : Change F G)

def leg (x : K.Obj) (i : Nat) : J.Hom (F.obj x) (node F G x i) :=
  s.edge (K.one x) 0 i (Nat.zero_le _)

theorem leg_comm {x y : K.Obj} (f : K.Hom x y) (i j) (h : i ≤ j) :
    J.mul (s.leg x i) (s.edge f i j h) = J.mul (F.map f) (s.leg y j) := by
  have a := s.mul (K.one x) f 0 i j (Nat.zero_le _) h
  have b := s.mul f (K.one y) 0 0 j (Nat.zero_le _) (Nat.zero_le _)
  rw [K.left] at a
  rw [K.right] at b
  exact a.trans b.symm

theorem leg0 (x : K.Obj) : s.leg x 0 = J.one (F.obj x) := F.one x

theorem leg1 (x : K.Obj) : s.leg x 1 = s.val x := by
  change J.mul (s.val x) (G.map (K.one x)) = _
  rw [G.one,J.right]

def across (P : Diagram J) (a : Cone P (simplex n)) (t : Arrow n 1) :
    Cone (P.reindex F) (simplex n) where
  val p u := (P.res (s.leg p.first (Arrow.comp u t).first)).app
    (a.val (s.switch p (Arrow.comp u t)) u)
  natural := by
    intro l m v p u
    let w := Arrow.comp u t
    let b := s.switch p w
    change (P.obj (F.obj p.first)).act v
      ((P.res (s.leg p.first w.first)).app (a.val b u)) = _
    refine ((P.res (s.leg p.first w.first)).natural v (a.val b u)).symm.trans ?_
    refine (congrArg (P.res (s.leg p.first w.first)).app (a.natural v b u)).trans ?_
    refine (P.comp (s.leg p.first w.first) (b.front v) _).trans ?_
    have h := s.leg_comm (p.front v) w.first (v.comp w).first (w.low _ _)
    change (P.res (J.mul (s.leg p.first w.first) (s.edge (p.front v) _ _ (w.low _ _)))).app
      (a.val (b.res v) (v.comp u)) = _
    erw [h,← P.comp]
    rfl

def endMap (P : Diagram J) : Map P.limit (P.reindex F).limit where
  app a :=
    { val := fun p u => (P.res (s.val p.first)).app (a.val (p.post G) u)
      natural := by
        intro m n v p u
        change (P.obj (F.obj p.first)).act v ((P.res (s.val p.first)).app (a.val (p.post G) u)) = _
        exact ((P.res (s.val p.first)).natural v (a.val (p.post G) u)).symm.trans
          ((congrArg (P.res (s.val p.first)).app (a.natural v (p.post G) u)).trans
            ((P.comp (s.val p.first) (G.map (p.front v)) _).trans
              ((congrArg (fun f => (P.res f).app (a.val ((p.res v).post G) (v.comp u)))
                (s.natural (p.front v)).symm).trans
                  (P.comp (F.map (p.front v)) (s.val _) _).symm))) }
  natural _ _ := rfl

def homotopy (P : Diagram J) : Homotopy (P.restrict F) (s.endMap P) where
  run := s.across P
  natural _ _ _ := rfl
  start := by
    intro n a
    apply Cone.ext
    intro m p u
    change (P.res (s.leg p.first 0)).app (a.val (p.post F) u) = _
    erw [s.leg0,P.unit]
    rfl
  finish := by
    intro n a
    apply Cone.ext
    intro m p u
    change (P.res (s.leg p.first 1)).app (a.val (p.post G) u) = _
    erw [s.leg1]
    rfl

end Change
end WeakUnits.Bar
