module
public import WeakUnits.HorizontalCells

@[expose] public section

/-! # Solving a horizontal skeleton by successive extension of a maximal section -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {B : Space.{0} (n+1)} {X : Space.{v} (n+1)} {Y : Space.{w} (n+1)}
    {f : Hom X Y} {U : Part B}

variable {P : Condition B X}

def Stage (P : Condition B X) (m : Nat) : Prop :=
  ∀ {T : Space.{0} n} (U : Part T) (s : Hom (tensor m T) B)
    (v : Hom (frame m U).obj X),
    (∀ {q k} (x : (frame m U).obj.pt q k), P (s.app x.val) (v.app x)) →
    ∃ w : Hom (tensor m T) X, (incl (frame m U)).comp w = v ∧
      ∀ {q k} (x : (tensor m T).pt q k), P (s.app x) (w.app x)

variable (d : Partial P)

def dom := d.pull (Hom.id B)

def seen (h : Lower (dom d) m) : Hom (frame m (slice (dom d) m)).obj X where
  app x := (d.read (Hom.id B)).app ⟨_,(h.old x.val).mpr x.property⟩
  nat a s x := (congrArg (d.read (Hom.id B)).app (Subtype.ext ((cover B m).nat a s x.val))).trans
    ((d.read (Hom.id B)).nat a s ⟨_,(h.old x.val).mpr x.property⟩)

variable (h : Lower (dom d) m) (v : Hom (tensor m (layer B m)) X)
    (e : (incl (frame m (slice (dom d) m))).comp v = seen d h)
    (ok : ∀ {q k} (x : (tensor m (layer B m)).pt q k), P ((cover B m).app x) (v.app x))

include e in
theorem agrees {q : Shape (n+1)} (x : (tensor m (layer B m)).pt q k) {y}
    (t : d.graph ((cover B m).app x) y) : v.app x = y :=
  let u : (frame m (slice (dom d) m)).obj.pt q k := ⟨x,(h.old x).mp ⟨y,t⟩⟩
  (app_eq e u).trans (d.unique ((h.old x).mpr u.property).choose_spec t)

def grow (e : (incl (frame m (slice (dom d) m))).comp v = seen d h)
    (ok : ∀ {q k} (x : (tensor m (layer B m)).pt q k), P ((cover B m).app x) (v.app x)) :
    Partial P where
  graph {p k} x y := d.graph x y ∨
    ∃ z : (tensor m (layer B m)).pt p k, (cover B m).app z = x ∧ v.app z = y
  unique := by
    rintro p k x y z (j|⟨u,rfl,rfl⟩) (l|⟨w,l,rfl⟩)
    · exact d.unique j l
    · subst x
      exact (agrees d h v e _ j).symm
    · exact agrees d h v e _ l
    by_cases t : (dom d).has ((cover B m).app w)
    · obtain ⟨y,a⟩ := t
      exact (agrees d h v e u (l ▸ a)).trans (agrees d h v e w a).symm
    exact congrArg v.app (h.unique t l).symm
  stable := by
    rintro p q k l a s x y (j|⟨u,rfl,rfl⟩)
    · exact .inl (d.stable a s j)
    exact .inr ⟨_,(cover B m).nat a s u,v.nat a s u⟩
  valid := by
    rintro p k x y (j|⟨u,rfl,rfl⟩)
    · exact d.valid j
    exact ok u

theorem advance (maximal : ∀ b, d.Le b → b.Le d) (h : Lower (dom d) m) (k : Stage P m)
    {p l} (x : (layer B m).pt p l) : (dom d).has x := by
  obtain ⟨w,g,r⟩ := k _ (cover B m) (seen d h)
    (fun u => d.valid ((h.old u.val).mpr u.property).choose_spec)
  exact ⟨_,maximal (grow d h w g r) (fun j => .inl j)
    (.inr ⟨(Delta.ident m,x),act_id x,rfl⟩)⟩

theorem advance_to (maximal : ∀ b, d.Le b → b.Le d)
    (l : ∀ i, i < m → Stage P i) : Lower (dom d) m := by
  induction m with
  | zero => exact fun {_} e => by omega
  | succ m ih =>
    have v : Lower (dom d) m := ih (fun i h => l i (by omega))
    intro i e p k x
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|j
    · exact advance d maximal v (l _ e) x
    exact v j x

end Rows

end
end WeakUnits.Rezk.Kan
