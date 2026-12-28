module
public import WeakUnits.BinarySegalAction

@[expose] public section

/-! # Composition of families in a complete Segal space and its invariance -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

section
variable {A : Space.{w} 0} {B : Space.{z} 0}

def pair (f : Hom K A) (g : Hom K B) : Hom K (prod A B) :=
  ⟨fun x => (f.app x,g.app x),fun b s x => Prod.ext (f.nat b s x) (g.nat b s x)⟩

theorem paired {f f' : Hom K A} {g g' : Hom K B} (p : Homotopic f f') (q : Homotopic g g') :
    Homotopic (pair f g) (pair f' g') := by
  refine Homotopic.trans (g := pair f' g) ?_ ?_
  · induction p with
    | edge w => exact .edge (pair w ((forget _).comp g))
    | refl => exact .refl _
    | symm _ h => exact h.symm
    | trans _ _ h k => exact h.trans k
  induction q with
  | edge w => exact .edge (pair ((forget _).comp f') w)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
end

abbrev Composes (d : CSS.Complete X) (a : Hom K (fixedHom X x y))
    (b : Hom K (fixedHom X y t)) (c : Hom K (fixedHom X x t)) :=
  Homotopic c ((pair a b).comp (compose d x y t))

variable {d : CSS.Complete X} {e : CSS.Complete Y}
    {a : Hom K (fixedHom X x y)} {b : Hom K (fixedHom X y t)} {c : Hom K (fixedHom X x t)}

theorem Composes.change (h : Composes d a b c) {u : Hom K (fixedHom X x y)}
    {v : Hom K (fixedHom X y t)} {w : Hom K (fixedHom X x t)}
    (p : Homotopic a u) (q : Homotopic b v) (r : Homotopic c w) : Composes d u v w :=
  r.symm.trans (h.trans ((paired p q).post _))

theorem Composes.pull (h : Composes d a b c) (s : Hom L K) :
    Composes d (s.comp a) (s.comp b) (s.comp c) := h.pre s

theorem Composes.push (h : Composes d a b c) (e : CSS.Complete Y) (g : Hom X Y)
    (l : g.app x = x') (m : g.app y = y') (r : g.app t = t') :
    Composes e (a.comp (matched g l m)) (b.comp (matched g m r)) (c.comp (matched g l r)) :=
  (h.post _).trans ((action g l m r d e).pre (pair a b))

theorem reflects (d : CSS.Complete X) (g : Hom X Y)
    (l : g.app x = x') (m : g.app y = y') (r : g.app t = t')
    (v : Invertible (matched g l r))
    (h : Composes e (a.comp (matched g l m)) (b.comp (matched g m r)) (c.comp (matched g l r))) :
    Composes d a b c :=
  v.reflect (h.trans ((action g l m r d e).pre (pair a b)).symm)

end
end WeakUnits.Rezk.Kan.MG.Triangle
