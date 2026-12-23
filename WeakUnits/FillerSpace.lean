module
public import WeakUnits.FillerParameters

@[expose] public section

/-! # Filling arbitrary parameter boundaries in the space of solutions -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

def first (W : Sub L) (K : Simp) : Sub (times L K) :=
  ⟨fun t => W.has t.1,fun u _ h => W.stable u h⟩

def second (L : Simp) (U : Sub K) : Sub (times L K) :=
  ⟨fun t => U.has t.2,fun u _ h => U.stable u h⟩

def outer (a : PartialMap W (space p l r)) : PartialMap (first W K) X where
  val t h := evaluate (a.val t.1 h) t.2
  natural v t h := (congrArg (fun s => evaluate s (K.act v t.2))
    (a.natural v t.1 h)).trans (evaluate_res _ _ _)

def inner (L : Simp) (l : PartialMap U X) : PartialMap (second L U) X :=
  ⟨fun t h => l.val t.2 h,fun v t h => l.natural v t.2 h⟩

theorem agree (a : PartialMap W (space p l r)) : (outer a).EqualOn (inner L l) :=
  fun t h k => ((a.val t.1 h).property t.2 (Arrow.ident _)).1 k

noncomputable def attach (a : PartialMap W (space p l r)) : PartialMap (wall W U) X :=
  (outer a).glue (inner L l) (agree a)

theorem fixed (e : l.post p = r.restr (inc U)) (a : PartialMap W (space p l r)) :
    Fixed p l r (attach a) := by
  refine ⟨fun t s h => (outer a).second _ (agree a) (t,s) h,?_⟩
  intro m t h
  rcases h with v|v
  · exact (congrArg p.app ((outer a).first _ (agree a) t v)).trans
      (((a.val t.1 v).property t.2 (Arrow.ident _)).2)
  exact (congrArg p.app ((outer a).second _ (agree a) t v)).trans (compatible e v)

theorem acyclic (e : l.post p = r.restr (inc U)) (k : Extensible p l r) :
    Acyclic (space p l r) := by
  intro L W a
  obtain ⟨q,h,v⟩ := k W (attach a) (fixed e a)
  have c : Fixed p l r (q.restr (inc (wall (full L) U))) := by
    exact ⟨fun t s i => (val_eq h (t,s) (.inr i)).trans ((fixed e a).1 t s i),
      fun z _ => v z⟩
  refine ⟨(curry _ c).global,?_⟩
  intro m t d
  apply Subtype.ext
  apply Map.ext
  rintro n ⟨s,u⟩
  have w := W.stable u d
  exact (val_eq h (L.act u t,s) (.inl w)).trans
    (((outer a).first _ (agree a) (L.act u t,s) w).trans
      (congrArg (fun z => evaluate z s) (a.natural u t d)))

theorem Acyclic.point (h : Acyclic X) : Nonempty (X.obj 0) := by
  obtain ⟨f,_⟩ := h (empty (simplex 0)) ⟨fun _ k => False.elim k,fun _ _ k => False.elim k⟩
  exact ⟨f.app (Arrow.ident _)⟩

end WeakUnits.Pasting.Fillers
