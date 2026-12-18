module
public import WeakUnits.AnchoredSimplex

@[expose] public section

/-! # Coherent lifts of all vertices of a simplex for a surjective Kan fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Transport
open Track PathObject
variable {p : Map X Y} {i j : Fin 2}

structure Starts (p : Map X Y) where
  pick : Y.obj 0 → X.obj 0
  eq : ∀ t, p.app (pick t) = t

variable (s : Starts p)

def data₁ (v : Y.obj n) (b : Fin (n+1)) : (data p 1).obj n :=
  ⟨X.constant (s.pick (Y.act (Arrow.pick b) v)) n,link v b false,(p.natural (Arrow.drop n) _).trans
    ((congrArg (fun z => Y.constant z n) (s.eq _)).trans (first v b).symm)⟩

theorem data₁_natural (u : Arrow m n) (v : Y.obj n) (b : Fin (m+1)) :
    (data p 1).act u (data₁ s v (vertex u b)) = data₁ s (Y.act u v) b := by
  apply LiftAt.ext _ (link_natural u v b false)
  exact (X.constant_natural _ u).trans (congrArg (fun t => X.constant (s.pick t) m)
    (Y.comp (Arrow.pick b) u v).symm)

variable (g : Map (data p 1) X)
  (h : ∀ {n} (x : (data p 1).obj n), p.app (g.app x) = (ev Y 0).app x.step)

def data₂ (v : Y.obj n) (b : Fin (n+1)) : (data p 0).obj n :=
  ⟨g.app (data₁ s v b),link v b true,(h _).trans (middle v b)⟩

theorem data₂_natural (u : Arrow m n) (v : Y.obj n) (b : Fin (m+1)) :
    (data p 0).act u (data₂ s g h v (vertex u b)) = data₂ s g h (Y.act u v) b :=
  LiftAt.ext ((g.natural u _).symm.trans (congrArg g.app (data₁_natural s u v b)))
    (link_natural _ _ b true)

noncomputable def anchors (k : KanFibration p) (v : Function.Surjective (@p.app 0)) :
    Anchors p := by
  apply Classical.choice
  let f : Starts p := ⟨fun y => (v y).choose,fun y => (v y).choose_spec⟩
  obtain ⟨a,l⟩ := carry k 1 0
  obtain ⟨b,r⟩ := carry k 0 1
  exact ⟨⟨fun y i => b.app (data₂ f a l y i),fun y i => (r _).trans (last y i),
    fun u y i => (b.natural u _).symm.trans (congrArg b.app (data₂_natural f a l u y i))⟩⟩

/-- Coherent lifts indexed by a vertex of the parameter simplex. -/
theorem coherent (k : KanFibration p) (v : Function.Surjective (@p.app 0)) :
    ∃ f : ∀ {n}, Y.obj n → Fin (n+1) → X.obj n,
      (∀ {n} (y : Y.obj n) i, p.app (f y i) = y) ∧
      ∀ {m n} (u : Arrow m n) (y : Y.obj n) (i : Fin (m+1)),
        X.act u (f y ⟨_,Nat.lt_succ_of_le (u.bound i.val (Nat.le_of_lt_succ i.isLt))⟩) =
          f (Y.act u y) i := by
  let a := anchors k v
  exact ⟨a.choose,a.over,a.stable⟩

end Transport
end WeakUnits.Pasting
