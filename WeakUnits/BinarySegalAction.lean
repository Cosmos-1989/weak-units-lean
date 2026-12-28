module
public import WeakUnits.BinarySpineSection

@[expose] public section

/-! # A map of complete Segal spaces respects composition up to simplicial homotopy -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

variable (g : Hom X Y) (l : g.app x = x') (m : g.app y = y') (r : g.app t = t')

def send (l : g.app x = x') (m : g.app y = y') (r : g.app t = t') :
    Hom (diagram x y t) (diagram x' y' t') where
  app u := ⟨g.app u.val,by
    intro i
    have h : g.app (triple x y t i) = triple x' y' t' i := by
      rcases three i with rfl|rfl|rfl
      · exact l
      · exact m
      · exact r
    rw [← g.nat,u.property i,g.nat,h]⟩
  nat b s u := Subtype.ext (g.nat _ _ _)

theorem send_side (i j : Fin 3) (h : i ≤ j) {e : g.app (triple x y t i) = triple x' y' t' i}
    {v : g.app (triple x y t j) = triple x' y' t' j}
    (u : g.app x = x') (q : g.app y = y') (w : g.app t = t') :
    (send g u q w).comp (side (triple x' y' t') i j h) =
      (side (triple x y t) i j h).comp (matched g e v) := by
  apply Hom.ext
  intro p k z
  exact Subtype.ext (g.nat (join (Delta.edge i j h) (Op.ident p)) (Delta.ident k) z.val).symm

include l m r

theorem send_spine :
    (send g l m r).comp (spine x' y' t') =
      (spine x y t).comp (prodMap (matched g l m) (matched g m r)) := by
  apply Hom.ext
  intro p k z
  exact Prod.ext (app_eq (send_side g 0 1 (by decide) (e := l) (v := m) l m r) z)
    (app_eq (send_side g 1 2 (by decide) (e := m) (v := r) l m r) z)

theorem action (d : CSS.Complete X) (e : CSS.Complete Y) :
    Homotopic ((compose d x y t).comp (matched g l r))
      ((prodMap (matched g l m) (matched g m r)).comp (compose e x' y' t')) := by
  have a : ((fill d x y t).comp (send g l m r)).comp (long x' y' t') =
      (compose d x y t).comp (matched g l r) :=
    congrArg (Hom.comp (fill d x y t)) (send_side g 0 2 (by decide) (e := l) (v := r) l m r)
  have b : ((fill d x y t).comp (send g l m r)).comp (spine x' y' t') =
      prodMap (matched g l m) (matched g m r) :=
    (congrArg (Hom.comp (fill d x y t)) (send_spine g l m r)).trans
      (congrArg (fun z => Hom.comp z (prodMap (matched g l m) (matched g m r))) (face d x y t))
  have p := any_filler e ((fill d x y t).comp (send g l m r))
  rw [a,b] at p
  exact p

end
end WeakUnits.Rezk.Kan.MG.Triangle
