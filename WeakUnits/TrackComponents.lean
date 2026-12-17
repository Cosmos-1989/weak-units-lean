module
public import WeakUnits.TwoEndedTrack

@[expose] public section

/-! # Components met by a map and invariance along every partially defined track -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Map
variable (d : Map Y X)

def saturation : Sub X where
  has t := ∃ c, d.components c = X.quotient.app t
  stable := by
    rintro m n u t ⟨c,h⟩
    exact ⟨c,h.trans (X.quotient.natural u t).symm⟩

theorem sat (t : Y.obj n) : d.saturation.has (d.app t) :=
  ⟨Y.quotient.app t,(d.quotient_natural _).symm⟩

theorem inside_sat : Below d.range d.saturation := by
  rintro _ _ ⟨v,rfl⟩
  exact d.sat _

theorem reflects {x : X.obj n} (u : Arrow m n) (h : d.saturation.has (X.act u x)) :
    d.saturation.has x := by
  obtain ⟨c,e⟩ := h
  exact ⟨c,e.trans (X.quotient.natural _ _)⟩

end Map

namespace Track
variable (p : PartialMap (line V) X)

theorem at_vertex (s : K.obj 0) (h : V.has s) (t : Arrow 0 1) :
    X.quotient.app (p.val (m := 0) (s,t) h) =
      X.quotient.app (p.val (m := 1) (K.act (Arrow.drop 1) s,Arrow.ident 1)
        (V.stable (Arrow.drop 1) h)) := by
  have l : K.act t (K.act (Arrow.drop 1) s) = s :=
    (K.comp _ _ _).trans ((congrArg (fun u => K.act u s) Arrow.zero).trans (K.ident _))
  have step (v : K.obj 0) (k : V.has v) (e : v = s) :
      p.val (m := 0) (s,t) h = p.val (m := 0) (v,t) k := by subst v; rfl
  exact (congrArg X.quotient.app ((step _ _ l).trans
    (p.natural t (K.act (Arrow.drop 1) s,Arrow.ident 1) (V.stable (Arrow.drop 1) h)))).trans (X.quotient.natural t _)

theorem at_start (s : K.obj n) (h : V.has s) (t : Arrow n 1) :
    X.quotient.app (p.val (m := n) (s,t) h) = X.quotient.app ((along p 0).val s h) := by
  let u : Arrow 0 n := Arrow.pick 0
  have e (v : Arrow n 1) :
      X.quotient.app (p.val (m := n) (s,v) h) =
        X.quotient.app (p.val (m := 0) (K.act u s,u.comp v) (V.stable u h)) :=
    (X.quotient.natural u _).symm.trans
      (congrArg X.quotient.app (p.natural u (s,v) h).symm)
  exact ((e t).trans (at_vertex p _ _ _)).trans
    ((e (const 0 n)).trans (at_vertex p _ _ _)).symm

theorem sat {d : Map Y X} (s : K.obj n) (h : V.has s)
    (g : d.saturation.has ((along p 0).val s h)) (t : Arrow n 1) :
    d.saturation.has (p.val (m := n) (s,t) h) := by
  obtain ⟨c,e⟩ := g
  exact ⟨c,e.trans (at_start p s h t).symm⟩

end Track
end WeakUnits.Pasting
