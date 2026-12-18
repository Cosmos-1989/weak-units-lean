module
public import WeakUnits.VerticalEvaluation

@[expose] public section

/-! # Fibrewise equivalence is invariant under a homotopy of squares -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace PathObject
open Track

open Arc (fibre)
variable (p : Map X Y)

variable (q : Map A B) {f g : Map X A} {r s : Map Y B} (H : Homotopy f g) (L : Homotopy r s)

def strand (x : X.obj n) : (path A).obj n where
  app w := H.run (X.act w.2 x) w.1
  natural u w := (congrArg (fun t => H.run t (u.comp w.1)) (X.comp u w.2 x).symm).trans
    (H.natural u _ w.1)

theorem strand_natural (u : Arrow m n) (x : X.obj n) :
    strand H (X.act u x) = (path A).act u (strand H x) :=
  Map.ext fun w => congrArg (fun t => H.run t w.1) (X.comp w.2 u x)

theorem source (x : X.obj n) : (ev A 0).app (strand H x) = f.app x :=
  (H.start _).trans (congrArg f.app (X.ident x))

theorem target (x : X.obj n) : (ev A 1).app (strand H x) = g.app x :=
  (H.finish _).trans (congrArg g.app (X.ident x))

variable (w : ∀ {m} (t : X.obj m) (u : Arrow m 1), q.app (H.run t u) = L.run (p.app t) u)

def liftOn (x : Y.obj 0) :
    Map (fibre p x).toSimp (fibre (paths q) (strand L x)).toSimp where
  app t := ⟨strand H t.val,by
    refine Eq.trans ?_ ((congrArg (strand L) t.property).trans (strand_natural L _ _))
    exact Map.ext fun v => (w _ _).trans
      (congrArg (fun z => L.run z v.1) (p.natural v.2 _))⟩
  natural u t := Subtype.ext (strand_natural H u t.val)

include w in
theorem move (k : KanFibration q) (x : Y.obj 0)
    (a : ∀ {m} (t : X.obj m), q.app (f.app t) = r.app (p.app t))
    (b : ∀ {m} (t : X.obj m), q.app (g.app t) = s.app (p.app t)) :
    HEquiv (Over.map p q a (rfl : r.app x = _)) ↔ HEquiv (Over.map p q b (rfl : s.app x = _)) := by
  have u : (liftOn p q H L w x).thenMap (endOn q 0 (source L x)) =
      Over.map p q a (rfl : r.app x = _) :=
    Map.ext fun t => Subtype.ext (source H t.val)
  have v : (liftOn p q H L w x).thenMap (endOn q 1 (target L x)) =
      Over.map p q b (rfl : s.app x = _) :=
    Map.ext fun t => Subtype.ext (target H t.val)
  rw [← u,← v]
  have j := end_equiv q k 0 (source L x)
  have l := end_equiv q k 1 (target L x)
  exact ⟨fun e => (HEquiv.cancel_right j e).comp l,fun e => (HEquiv.cancel_right l e).comp j⟩


end PathObject
end WeakUnits.Pasting
