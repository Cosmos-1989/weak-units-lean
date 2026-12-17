module
public import WeakUnits.FixedLower
public import WeakUnits.SimplicialIso
public import WeakUnits.BoundaryValues

@[expose] public section

/-! # A complete assignment on the lower skeleton of the top globe -/
namespace WeakUnits.Theta
open Site Collapse
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X : Pre C}

structure ParallelPair (S : Support C) (z : C.Obj) (K : SetPre C) where
  side : Bool → K.obj z
  agree : ∀ {x} (f : C.hom x z), ¬ S.active f →
    K.res f (side false) = K.res f (side true)

namespace ParallelPair

theorem ext {p q : ParallelPair S z K} (h : ∀ e, p.side e = q.side e) : p = q := by
  cases p; cases q
  cases funext h
  rfl

def map (p : ParallelPair S z K) (a : NatMap K L) : ParallelPair S z L where
  side e := a.app (p.side e)
  agree f k := by rw [← a.natural,← a.natural,p.agree f k]

def image (p : ParallelPair S z K) (a : Transform K.const X) : ParallelPair S z (X.level 0) :=
  p.map (a.level 0)

theorem degenerate (p : ParallelPair S z K) (a : Transform K.const X) (e) (n) :
    (X.obj z).constant ((p.image a).side e) n = (a.val z).app (m := n) (p.side e) :=
  ((a.val z).natural (Pasting.Arrow.drop n) (p.side e)).symm

end ParallelPair

structure Rim (d : Height S) (z w : C.Obj) extends GlobeFaces S z w where
  skeleton : d.sk w = S.proper w

noncomputable def topRim (n) : Rim (height (n+1))
    ((Reduction.top n).i.obj (topGlobe n).obj) (topGlobe (n+1)).obj :=
  ⟨GlobeFaces.highest n,sk_top (n+1)⟩

namespace Rim
variable (r : Rim d z w)

include r in
theorem border (f : C.hom x w) : (d.sk w).has f ↔ ¬ S.active f := by
  rw [r.skeleton,S.proper_iff]

theorem inSk (e) : (d.sk w).has (r.face e) := (r.border _).mpr (r.misses e)

def pair (b : Label (d.sk w) K) : ParallelPair S z K where
  side e := b.val _ (r.inSk e)
  agree f k := (b.natural f _ (r.inSk false)).symm.trans
    ((b.congr _ _ ((r.meet f f).mpr ⟨rfl,k⟩)).trans (b.natural f _ (r.inSk true)))

theorem pair_one : Function.Injective (r.pair (K := K)) := by
  intro p q h
  apply Label.ext
  intro x f u
  obtain ⟨e,g,rfl⟩ := r.cover f ((r.border f).mp u)
  exact (p.natural g _ (r.inSk e)).trans
    ((congrArg (K.res g) (congrArg (fun v => ParallelPair.side v e) h)).trans
      (q.natural g _ (r.inSk e)).symm)

theorem pair_onto (p : ParallelPair S z K) : ∃ b, r.pair b = p := by
  obtain ⟨l,m,_⟩ := r.values K p.side p.agree
  exact ⟨⟨fun f h => l.val f ((r.border _).mp h),fun g f h => l.natural f g _ _⟩,ParallelPair.ext m⟩

noncomputable def bound (p : ParallelPair S z K) := (r.pair_onto p).choose

theorem pair_bound (p : ParallelPair S z K) : r.pair (r.bound p) = p :=
  (r.pair_onto p).choose_spec

theorem bound_pair (b : Label (d.sk w) K) : r.bound (r.pair b) = b :=
  r.pair_one (r.pair_bound _)

theorem pair_post (b : Label (d.sk w) K) (p : NatMap K L) :
    r.pair (b.post p) = (r.pair b).map p := rfl

def fibre (X : Pre C) (p : ParallelPair S z (X.level 0)) : Pasting.Simp where
  obj n := {t : (X.obj w).obj n // ∀ e, (X.act (r.face e)).app t =
    (X.obj z).constant (p.side e) n}
  act u t := ⟨(X.obj w).act u t.val,fun e => by
    rw [(X.act _).natural,t.property e]
    exact (X.obj _).constant_natural _ _⟩
  ident t := Subtype.ext ((X.obj _).ident t.val)
  comp u v t := Subtype.ext ((X.obj _).comp u v t.val)

def ZeroFibres (X : Pre C) : Prop :=
  ∀ p : ParallelPair S z (X.level 0), Pasting.Truncated (r.fibre X p)

end Rim
end WeakUnits.Theta
