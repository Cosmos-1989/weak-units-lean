module
public import WeakUnits.EndpointFibration

@[expose] public section

/-! # Evaluation of a homotopy over the base on the space of cells ending at a given point -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}

namespace Path
variable {P Q : Over Z} {a b : Hom P Q} (H : Path a b)

def traced : Map P.space (path Q.space) where
  app x := {
    app := fun u => H.run (P.space.act u.2 x) u.1
    natural := fun t u =>
      (congrArg (fun y => H.run y (t.comp u.1)) (P.space.comp t u.2 x).symm).trans
        (H.natural t _ _) }
  natural t x := Map.ext fun u => congrArg (fun y => H.run y u.1) (P.space.comp u.2 t x)

theorem begins (x : P.space.obj m) : (ev Q.space 0).app (H.traced.app x) = a.map.app x :=
  (H.start _).trans (congrArg a.map.app (P.space.ident x))

theorem ends (x : P.space.obj m) : (ev Q.space 1).app (H.traced.app x) = b.map.app x :=
  (H.finish _).trans (congrArg b.map.app (P.space.ident x))

variable (e : Fin 2 → Q.space.obj 0) (w : Z.obj 1) (h : ∀ i, Q.proj.app (e i) = atEnd w i)
variable (c : w = Z.constant (Q.proj.app (e 1)) 1)

include c in
theorem lower (x : (ending b e).obj m) :
    (paths Q.proj).app (H.traced.app x.val) = (path Z).constant (walk w) m := by
  subst w
  apply Map.ext
  intro k u
  refine (H.fixed _ _).trans ?_
  refine (b.base _).symm.trans ?_
  refine (congrArg Q.proj.app ((b.map.natural u.2 x.val).trans
    ((congrArg (Q.space.act u.2) x.property).trans (Q.space.constant_natural _ _)))).trans ?_
  exact (Q.proj.natural _ _).trans (Z.constant_natural _ u.1).symm

def anchored (c : w = Z.constant (Q.proj.app (e 1)) 1) :
    Map (ending b e) (Moving.fixed Q.proj w (mark Q.proj w e h 1)) where
  app x := ⟨⟨H.traced.app x.val,H.lower e w c x⟩,Subtype.ext ((H.ends _).trans x.property)⟩
  natural t x := Subtype.ext (Subtype.ext (H.traced.natural t x.val))

end Path

end WeakUnits.Pasting.Over
