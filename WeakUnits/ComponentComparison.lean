module
public import WeakUnits.ComponentPullback

@[expose] public section

/-! # Recognition by two successive restrictions to unions of components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

theorem via_square (f : Map X Y) (b : Map Y B) (p : Map X R.toSimp)
    (l : HEquiv b) (r : Closed R) (e : HEquiv p)
    (w : ∀ {n} (x : X.obj n), b.app (f.app x) = (p.app x).val) :
    HEquiv (target f (T := pull b R) (fun x =>
      (congrArg R.has (w x)).mpr (p.app x).property)) := by
  apply HEquiv.cancel_right (pull_equiv r l)
  exact (congrArg HEquiv (Map.ext fun x => Subtype.ext (w x))).mpr e

theorem test_iff {p : Map Z S.toSimp} {q : Map Z T.toSimp} (t : Closed T) (a : HEquiv p)
    (w : ∀ {n} (z : Z.obj n), f.app (p.app z).val = (q.app z).val)
    (d : ∀ {n} (x : X.obj n), T.has (f.app x) → S.has x) :
    ∀ {n} (x : X.obj n), T.has (f.app x) ↔ S.has x := by
  obtain ⟨g,_,l⟩ := a
  intro n x
  refine ⟨d x,fun h => ?_⟩
  let v : S.toSimp.obj n := ⟨x,h⟩
  exact t.pullback (S.incl.thenMap f) (l.same v) ((congrArg T.has (w (g.app v))).mpr (q.app _).property)

theorem compare (f : Map X Y) (p : Map Z S.toSimp) (q : Map Z T.toSimp)
    (b : Map Y B) (g : Map X R.toSimp)
    (s : Closed S) (t : Closed T) (r : Closed R) (a : HEquiv p)
    (l : HEquiv b) (e : HEquiv g)
    (v : ∀ {n} (x : X.obj n), b.app (f.app x) = (g.app x).val)
    (w : ∀ {n} (z : Z.obj n), f.app (p.app z).val = (q.app z).val)
    (d : ∀ {n} (x : X.obj n), T.has (f.app x) → S.has x)
    (h : ∀ {n} (y : Y.obj n), T.has y → R.has (b.app y)) :
    HEquiv q := by
  have c := via_square f b g l r e v
  have u := cut_down t s (D := pull b R) h _ c (test_iff t a w d)
  exact (congrArg HEquiv (Map.ext fun z => Subtype.ext (w z))).mp (a.comp u)

end ComponentsOf
end WeakUnits.Pasting
