module
public import WeakUnits.Descent
public import WeakUnits.CoreReduction

@[expose] public section

/-! # Lifting varying nerves after restriction to the lower shapes -/
namespace WeakUnits.Theta.Descent
open Site Pasting
variable {C D : Cat} {X : SetPre D} {I : CutMaps.Thin}
    {T : Pre C} {Y : Simp} {U V : Sub Y} {Q : Index X I}

def Index.pull (Q : Index X I) (F : Fun C D) : Index (X.pull F) I where
  allow s := Q.allow s
  res f := Q.res (F.map f)

theorem Family.congr {X : SetPre C} {Q : Index X I} (p : Family T Q U V)
    {x} {s u : X.obj x} {n} (e : s = u) (t : (tube I Y).obj n) h k :
    (p.atSec s).val t h = (p.atSec u).val t k := by
  cases e
  rfl

variable (H : Reduction C D)

def raiseFamily (a : Family (T.pull H.i) Q U V) : Family T (Q.pull H.r) U V where
  atSec s := (a.atSec s).post (T.act (H.projection _))
  natural := by
    intro x y n f s t h
    have k := a.natural (H.r.map f) s t h
    exact (congrArg (T.act (H.projection x)).app k).trans
      ((T.comp _ _ _).trans (by rw [← H.projection_natural]; exact (T.comp f _ _).symm))

def takeFamily (a : Family T (Q.pull H.r) U V) : Family (T.pull H.i) Q U V where
  atSec s := (a.atSec (X.res (H.counit _) s)).restr (restricts Q U V (H.counit _) s)
  natural := by
    intro x y n f s t h
    have e : X.res (H.counit x) (X.res f s) =
        X.res (H.r.map (H.i.map f)) (X.res (H.counit y) s) := by
      rw [X.comp,X.comp,H.counit_natural]
    exact (a.congr (x := H.i.obj x) e t _ _).trans
      (a.natural (H.i.map f) _ t (restricts Q U V (H.counit y) s t h))

theorem restrict (h : Injective T) : Injective (T.pull H.i) := by
  intro X I Q c Y U V u a
  obtain ⟨b,g⟩ := h (Q.pull H.r) (fun s => c s) u (raiseFamily H a)
  refine ⟨takeFamily H (Q := Index.all X I) b,?_⟩
  intro x n s t k l
  have e := a.natural (H.counit x) s t k
  have d := g (x := H.i.obj x) (X.res (H.counit x) s) t
    (restricts Q U V (H.counit x) s t k) (restricts (Index.all X I) U V (H.counit x) s t l)
  refine Eq.trans ?_ d
  refine Eq.symm ((congrArg (T.act (H.projection (H.i.obj x))).app e).trans ?_)
  exact (T.comp (H.projection (H.i.obj x)) (H.i.map (H.counit x)) _).trans
    (by rw [H.triangle_i]; exact T.ident _)

end WeakUnits.Theta.Descent
