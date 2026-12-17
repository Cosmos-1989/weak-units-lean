module
public import WeakUnits.ProductSquares

@[expose] public section

/-! # Lifting histories through a single active slot -/
namespace WeakUnits.Rewriting
open Cube Marked
variable {P : Rules} {Z : Three P} {I J : Type} {x y z : Cell P}
    {l k : Steps3 Z} {w : Slot}

namespace Slot

noncomputable def carry (w : Slot) (y : Cell P) (l : Steps3 Z) : Steps3 Z :=
  l.map (w.mount y)

theorem Fits.endpt (e : w.Fits x y) (h : Run3 x l z) : w.Fits z y :=
  e.replace h.parallel (.refl _)

theorem Fits.run (e : w.Fits x y) (h : Run3 x l z) :
    Run3 (w.prod x y) (w.carry y l) (w.prod z y) := by
  induction h with
  | nil => exact .nil _
  | @cons x z a l t _ ih =>
    subst x
    have g := (ok_side w a y false).mpr e
    exact .cons (g.at_edge false).symm ((g.at_edge true).symm ▸ ih (g.side true))

theorem Fits.shift (e : w.Fits x y) (h : Run3 x l z) (m : Shift l k) :
    Shift (w.carry y l) (w.carry y k) := by
  induction m generalizing x with
  | @first a b c d l g =>
    obtain ⟨rfl,_⟩ := Run3.cons_iff.mp h
    exact .first _ (((ok_side w a y false).mpr e).swap g)
  | @later a _ _ _ ih =>
    obtain ⟨rfl,k⟩ := Run3.cons_iff.mp h
    exact .later _ (ih (((ok_side w a y false).mpr e).side true) k)

theorem Fits.exchange (e : w.Fits x y) (h : Run3 x l z) (m : Exchange3 l k) :
    Exchange3 (w.carry y l) (w.carry y k) := by
  induction m with
  | refl => exact .refl _
  | step g _ ih => exact .step (e.shift h g) (ih (g.preserves h))

noncomputable def named (w : Slot) (y : Cell P) (f : I → J) (s : Script Z I) : Script Z J :=
  s.map (Prod.map f (w.mount y))

@[simp] theorem plain_named (w : Slot) (y : Cell P) (f : I → J) (s : Script Z I) :
    plain (w.named y f s) = w.carry y (plain s) := by
  simp [named,plain,carry,Function.comp_def]

@[simp] theorem labels_named (w : Slot) (y : Cell P) (f : I → J) (s : Script Z I) :
    labels (w.named y f s) = (labels s).map f := by
  simp [named,labels,Function.comp_def]

variable {s t : Script Z I}

theorem Fits.move (f : I → J) (e : w.Fits x y) (h : Run3 x (plain s) z) (m : Move s t) :
    Move (w.named y f s) (w.named y f t) := by
  induction m generalizing x with
  | @first a b c d i j l g =>
    obtain ⟨rfl,_⟩ := Run3.cons_iff.mp h
    exact .first (f i) (f j) _ (((ok_side w a y false).mpr e).swap g)
  | later a _ ih =>
    obtain ⟨rfl,k⟩ := Run3.cons_iff.mp h
    exact .later _ (ih (((ok_side w a.2 y false).mpr e).side true) k)

theorem Fits.reach (f : I → J) (e : w.Fits x y) (h : Run3 x (plain s) z) (m : Reach s t) :
    Reach (w.named y f s) (w.named y f t) := by
  obtain ⟨_,p⟩ := m
  induction p with
  | done => exact .refl _
  | next g _ _ ih => exact (Reach.step (e.move f h g)).trans (ih (g.plain_shift.preserves h))

end Slot

namespace Marked.Reach
variable {s t u v : Script Z I}

theorem after (p : Script Z I) (h : Reach s t) : Reach (p ++ s) (p ++ t) := by
  obtain ⟨_,r⟩ := h
  induction r with
  | done => exact .refl _
  | next g _ _ ih => exact (Reach.step (g.after p)).trans ih

theorem suffix (h : Reach s t) (p : Script Z I) : Reach (s ++ p) (t ++ p) := by
  obtain ⟨_,r⟩ := h
  induction r with
  | done => exact .refl _
  | next g _ _ ih => exact (Reach.step (g.suffix p)).trans ih

theorem append (h : Reach s t) (k : Reach u v) : Reach (s ++ u) (t ++ v) :=
  (h.suffix u).trans (k.after t)

theorem cons (a : I × Action Z) (h : Reach s t) : Reach (a::s) (a::t) :=
  h.after [a]

end Marked.Reach
end WeakUnits.Rewriting
