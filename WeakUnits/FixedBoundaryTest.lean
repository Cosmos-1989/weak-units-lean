module
public import WeakUnits.PrescribedLowerIso

@[expose] public section

/-! # Component and face tests without a choice of a right Kan extension -/
namespace WeakUnits.Theta.BoundaryTest
open Site Pasting
noncomputable section
variable {C D : Cat} {S : Support C} {T : Support D}
    {y : C.Obj} {z w : D.Obj}
/-- The fibre over two specified faces, in every simplicial degree. -/
def piece (d : GlobeFaces T z w) (X : Pre D) (c : Bool → (X.obj z).obj 0) : Simp where
  obj n := {t : (X.obj w).obj n // ∀ e, (X.act (d.face e)).app t = (X.obj z).constant (c e) n}
  act u t := ⟨(X.obj w).act u t.val,fun e => by
    rw [(X.act _).natural,t.property e]
    exact (X.obj _).constant_natural _ _⟩
  ident t := Subtype.ext ((X.obj _).ident t.val)
  comp u v t := Subtype.ext ((X.obj _).comp u v t.val)

def Zero (d : GlobeFaces T z w) (X : Pre D) : Prop :=
  ∀ p : ParallelPair T z (X.level 0), TrivialFibration (piece d X p.side).quotient

def Cells (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {A : SetPre D} (j : SetIso B (A.pull i)) (p : ParallelPair S y B) :=
  {c : A.obj w // ∀ e, A.res (d.face e) c = j.to.app (p.side e)}

/-- A coproduct of actual fibres before passing to components. -/
structure Strata (S : Support C) (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {X : Pre D} (a : Transform B.const (X.pull i)) {H : Pre D}
    (u : Transform H X) where
  endpoints : ParallelPair S y B → Bool → (X.obj (i.obj y)).obj 0
  faces : ∀ p e, endpoints p e = (a.val y).app (m := 0) (p.side e)
  insert : ∀ p, Map (piece d X (endpoints p)) (H.obj w)
  projects : ∀ p n (v : (piece d X (endpoints p)).obj n),
    (u.val w).app ((insert p).app v) = v.val
  sum : ∀ {L : Simp} (f : ∀ p, Map (piece d X (endpoints p)) L),
    ∃ g : Map (H.obj w) L, (∀ p, (insert p).thenMap g = f p) ∧
      ∀ h, (∀ p, (insert p).thenMap h = f p) → h = g

structure Components (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {X : Pre D} (a : Transform B.const (X.pull i)) (H : Pre D)
    (s : Transform B.const (H.pull i)) (S : Support C) {u : Transform H X}
    (m : Strata S i d a u) : Prop where
  strict : StrictSegal T H.pi
  quotient : ∃ q : Transform H H.pi.const, ∀ x,
    q.val x = (H.obj x).quotient ∧ TrivialFibration (q.val x)
  cells : ∃ j : SetIso B (H.pi.pull i),
    (∀ x t, j.to.app (x := x) t = (H.obj (i.obj x)).cls ((s.val x).app (m := 0) t)) ∧
    ∀ p : ParallelPair S y B,
      ∃ b : (piece d X (m.endpoints p)).components → Cells i d j p,
        (∀ c, (b c).val = (m.insert p).components c) ∧
        Function.Injective b ∧ ∀ t, ∃ c, b c = t

end
end WeakUnits.Theta.BoundaryTest
