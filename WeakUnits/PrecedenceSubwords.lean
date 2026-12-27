module
public import WeakUnits.PrecedenceProducts

@[expose] public section

/-! # Precedence on any fragment of a simple word is induced from the whole -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

namespace Earlier

theorem lift (v : Subword x y) (e : Earlier D x α β) : Earlier D y α β := by
  induction v with
  | refl => exact e
  | left p =>
    rcases hv p with p|p
    · exact (horiz p).mpr (.inl e)
    exact extend_left p e
  | right p =>
    rcases hv p with p|p
    · exact (horiz p).mpr (.inr e)
    exact extend_right p e
  | trans _ _ a b => exact b (a e)
  | pair p q _ _ a b => exact (horiz q).mpr (((horiz p).mp e).imp a b)

theorem restrict (v : Subword x y) (s : Simple y) (i : Present x α) (j : Present x β)
    (e : Earlier D y α β) : Earlier D x α β := by
  induction v with
  | refl => exact e
  | left p =>
    rcases hv p with f|f
    · rcases (horiz f).mp e with t|t
      · exact t
      exact (s.disjoint f i t.first).elim
    exact e.in_left f s j
  | right p =>
    rcases hv p with f|f
    · rcases (horiz f).mp e with t|t
      · exact (s.disjoint f t.last j).elim
      exact t
    exact e.in_right f s i
  | trans p q a b =>
    exact a (s.subword q) i j (b s (i.up p) (j.up p) e)
  | pair p q f g a b =>
    apply (horiz p).mpr
    rcases (horiz q).mp e with t|t
    · have left {c : Sigma G} (h : Present _ c) (k : Present _ c) : Present _ c :=
        ((present_sum p).mp h).resolve_right (fun d => s.disjoint q k (d.up g))
      exact .inl (a (s.subword (.left q)) (left i t.first) (left j t.last) t)
    have right {c : Sigma G} (h : Present _ c) (k : Present _ c) : Present _ c :=
      ((present_sum p).mp h).resolve_left (fun d => s.disjoint q (d.up f) k)
    exact .inr (b (s.subword (.right q)) (right i t.first) (right j t.last) t)

theorem across (p : H x y z) (u : Subword z t) (s : Simple t) (l : Present x α)
    (r : Present y β) : ¬ Earlier D t α β := by
  intro e
  have f := e.restrict u s (l.up (.left p)) (r.up (.right p))
  rcases (horiz p).mp f with h|h
  · exact (s.subword u).disjoint p h.last r
  exact (s.subword u).disjoint p l h.first

theorem across_rev (p : H x y z) (u : Subword z t) (s : Simple t) (l : Present x α)
    (r : Present y β) : ¬ Earlier D t β α := by
  intro e
  have f := e.restrict u s (r.up (.right p)) (l.up (.left p))
  rcases (horiz p).mp f with h|h
  · exact (s.subword u).disjoint p h.first r
  exact (s.subword u).disjoint p l h.last

theorem later (p : Vt x y z) (u : Subword z t) (s : Simple t) (l : Present x α)
    (r : Present y β) : ¬ Earlier D t β α :=
  fun e => no_reverse p (s.subword u) r l (e.restrict u s (r.up (.right p)) (l.up (.left p)))
end Earlier

end Paths

end
end WeakUnits.Cells.Plane
