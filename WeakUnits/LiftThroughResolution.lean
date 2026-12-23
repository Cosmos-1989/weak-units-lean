module
public import WeakUnits.FillerFrames
public import WeakUnits.PathComparison

@[expose] public section

/-! # Descent of a prescribed filling along a weak equivalence of Kan fibrations -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open MappingPath
variable {A B : Simp} {f : Map X Y} {g : Map A B}
    {a : Map X A} {b : Map Y B}

/-- A filler in a weakly equivalent mapping problem suffices. Its restriction
    on the source must equal the image of the given partial filler. -/
theorem descend (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
    (ka : KanFibration a) (kb : KanFibration b) (u : KanObject A) (v : KanObject B)
    (e : HEquiv f) (d : HEquiv g)
    (s : PartialMap W X) (t : Map L A) (q : Map L Y)
    (w : ∀ {n} (x : L.obj n) r, a.app (s.val x r) = t.app x)
    (r : ∀ {n} (x : L.obj n) k, f.app (s.val x k) = q.app x)
    (z : ∀ {n} (x : L.obj n), b.app (q.app x) = g.app (t.app x)) :
    ∃ j : Map L X, (∀ {n} (x : L.obj n) k, j.app x = s.val x k) ∧
      ∀ {n} (x : L.obj n), a.app (j.app x) = t.app x := by
  let c : Map L (Fork.obj b (last g)) :=
    Fork.pair q (t.thenMap (sectionMap g)) (fun x => (z x).trans (B.ident _).symm)
  have o : (s.post (sectionMap f)).post (finalMap a b h) = c.partial.restr (inc W) :=
    PartialMap.ext fun x k => Fork.Pair.ext ((Y.ident _).trans (r x k))
      ((MappingPath.natural a b h _).trans (congrArg (sectionMap g).app (w x k)))
  obtain ⟨j,l,m⟩ := final_trivial a b h ka kb u v e d (inc W) _ _ o
  exact ⟨j.global.thenMap (MappingPath.first f),fun x k => congrArg (MappingPath.first f).app (val_eq l x k),
    fun x => congrArg ((Fork.last b (last g)).thenMap (MappingPath.first g)).app (val_eq m x trivial)⟩
end WeakUnits.Pasting.Fillers
