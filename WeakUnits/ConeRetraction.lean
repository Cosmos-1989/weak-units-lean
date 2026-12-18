module
public import WeakUnits.InvariantFamilies
public import WeakUnits.ConeComponents

@[expose] public section

/-! # Contracting a coherent limit through two endofunctors and equivalent diagrams -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace Deform
variable {F G : Fun J J} {x : J.Obj}

def along (a : Change F G) (P : Diagram J) : NatMap (P.reindex G) (P.reindex F) where
  val u := P.res (a.val u)
  natural f t := (P.comp (a.val _) (G.map f) t).trans
    ((congrArg (fun v => (P.res v).app t) (a.natural f).symm).trans (P.comp _ _ _).symm)

theorem hom (a : Change F G) (P : Diagram J) :
    Homotopic (P.restrict F) ((P.restrict G).thenMap (along a P).onLimit) :=
  .step (a.homotopy P)

variable (a : Change (ident J) G) (b : Change F G)
    (r : NatMap (P.reindex F) P) (s : NatMap (P.reindex F) (P.reindex G))

theorem projection (k : ∀ x, KanObject (P.obj x)) (w : ∀ x, HEquiv (s.val x))
    (l : ∀ x n (t : (P.obj (F.obj x)).obj n), (P.res (a.val x)).app ((s.val x).app t) =
      (r.val x).app t)
    (j : ∀ x n (t : (P.obj (F.obj x)).obj n), (P.res (b.val x)).app ((s.val x).app t) = t) :
    Homotopic ((P.restrict F).thenMap r.onLimit) (identity P.limit) := by
  have h : HEquiv s.onLimit := s.equiv (fun x => k (F.obj x)) (fun x => k (G.obj x)) w
  have u : s.onLimit.thenMap (along a P).onLimit = r.onLimit :=
    Map.ext fun y => Cone.ext fun p v => l _ _ (y.val p v)
  have v : s.onLimit.thenMap (along b P).onLimit = identity (P.reindex F).limit :=
    Map.ext fun y => Cone.ext fun p v => j _ _ (y.val p v)
  obtain ⟨i,_,d⟩ := h
  have z : Homotopic (along a P).onLimit ((along b P).onLimit.thenMap r.onLimit) := by
    refine .trans (.symm (d.post (along a P).onLimit)) (.trans ?_ (d.post ((along b P).onLimit.thenMap r.onLimit)))
    apply Homotopic.of_eq
    exact congrArg i.thenMap (u.trans (congrArg (fun f => Map.thenMap f r.onLimit) v.symm))
  exact .trans ((hom b P).post r.onLimit) (.trans (z.symm.pre (P.restrict G)) (.symm (hom a P)))

theorem criterion (c : Change F (constant J x)) (p : Map (P.obj x) P.limit)
    (d : Homotopic ((P.restrict F).thenMap r.onLimit) (identity P.limit))
    (l : p.thenMap (P.eval x) = identity _)
    (e : ∀ n (t : (P.obj x).obj n) m (q : String J m) (u : Arrow m n),
      (p.app t).val q u = (r.val q.first).app ((P.res (c.val q.first)).app ((P.obj x).act u t))) :
    HEquiv p := by
  refine ⟨P.eval x,.of_eq l,.trans (.of_eq ?_) (.trans (.symm ((hom c P).post r.onLimit)) d)⟩
  apply Map.ext
  intro n t
  apply Cone.ext
  intro m q u
  exact (e n _ m q u).trans (congrArg (fun z => (r.val q.first).app ((P.res (c.val q.first)).app z))
    ((P.eval x).natural u t).symm)

end Deform
end Diagram
end WeakUnits.Bar
