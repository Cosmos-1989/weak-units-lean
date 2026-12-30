module
public import WeakUnits.DeformationOverBase

@[expose] public section

/-! # Preservation of the full space of fillers, with both boundary and base prescribed -/
namespace WeakUnits.Pasting.Fillers
open Track Arc
variable {X Y Z K : Simp} {p : Map X Z} {q : Map Y Z} {i : Map X Y}
    {U : Sub K} {l : PartialMap U X} {r : PartialMap (full K) Z}
namespace OverInclusion
variable (l : PartialMap U X) (r : PartialMap (full K) Z)
    (w : ∀ {n} (x : X.obj n), q.app (i.app x) = p.app x)
    (R : Retraction i p q)

def extend : Map (space p l r) (space q (l.post i) r) where
  app a := ⟨a.val.thenMap i,fun t u =>
    ⟨fun h => congrArg i.app ((a.property t u).1 h),
      (w _).trans (a.property t u).2⟩⟩
  natural _ _ := rfl

def restrictMap : Map (space q (l.post i) r) (space p l r) where
  app a := ⟨a.val.thenMap R.back,fun t u =>
    ⟨fun h => (congrArg R.back.app ((a.property t u).1 h)).trans (R.left _),
      (R.fixed _).trans (a.property t u).2⟩⟩
  natural _ _ := rfl

def deform :
    Homotopy ((restrictMap l r R).thenMap (extend l r w)) (identity _) where
  run a v :=
    ⟨⟨fun z => R.deform.run (a.val.app z) (z.2.comp v),fun u z =>
      (congrArg (fun t => R.deform.run t (u.comp (z.2.comp v))) (a.val.natural u z)).trans
        (R.deform.natural u _ _)⟩,fun t u =>
    ⟨fun h => (congrArg (fun y => R.deform.run y (u.comp v))
      ((a.property t u).1 h)).trans (R.rel _ _),
      (R.base _ _).trans (a.property t u).2⟩⟩
  natural _ _ _ := rfl
  start a := Subtype.ext (Map.ext fun z => R.deform.start (a.val.app z))
  finish a := Subtype.ext (Map.ext fun z => R.deform.finish (a.val.app z))

theorem equivalence (m : ∀ n, Function.Injective (@i.app n))
    (e : HEquiv i) (k : KanFibration p) (h : KanFibration q) :
    HEquiv (extend l r w) := by
  obtain ⟨t⟩ := retract m e k h w
  exact ⟨restrictMap l r t,.of_eq (Map.ext fun a => Subtype.ext
    (Map.ext fun z => t.left (a.val.app z))),.step (deform l r w t)⟩

end OverInclusion
end WeakUnits.Pasting.Fillers
