module
public import WeakUnits.EnrichedDisplayHoms

@[expose] public section

/-! # The comparison square for the recursive action on each original hom object -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Outer (CompleteSegal ob)
open Outer.DK (Dense onHom onHomAt sends)
open Pasting (Homotopic HEquiv)
variable {A B : Category n} {X Y : Pre (theta (n+1))}
open Cells.Native.Globular (Display recursive)
open Theta.Direct (Interval)
namespace Comparison
variable (p : Comparison A X) (q : Comparison B Y) {x y : A.O}
variable (F : Functor A B) (g : Transform X Y)
    (h : p.map.thenMap g = (onFunctor F).send.thenMap q.map)
    (P : Display (A.hom x y)) (Q : Display (B.hom (F.obj x) (F.obj y)))
theorem pasting {C : Theta.Cat} {K L M R S T : Pre C}
    (i : Transform K L) (j : Transform M R)
    (f : Transform K M) (g : Transform L R) (u : Transform L S) (v : Transform R T)
    (a : Transform K S) (b : Transform M T) (w : Transform S T)
    (weak : ∀ t, HEquiv (i.val t)) (fib : InjectiveFibrant T)
    (l : Related (i.thenMap u) a) (r : Related (j.thenMap v) b)
    (c : Related (i.thenMap g) (f.thenMap j)) (d : Related (a.thenMap w) (f.thenMap b)) :
    Interval (u.thenMap w) (g.thenMap v) := by
  apply Theta.Direct.Interval.of_related fib
  apply (Entire.into_equiv weak fib).one
  exact ((l.post w).trans d).trans (((c.post v).trans (r.pre f)).symm)

include h
theorem display_natural :
    Interval ((p.fromDisplay P).thenMap (onPairs p q F g h x y))
      ((P.action Q (F.arr x y)).thenMap (q.fromDisplay Q)) := by
  obtain ⟨u,l,r,_⟩ := fixed p q F g h x y
  exact pasting P.compare Q.compare (F.arr x y).send (P.action Q (F.arr x y))
    (p.fromDisplay P) (q.fromDisplay Q) (p.compare x y) (q.compare (F.obj x) (F.obj y))
    (onPairs p q F g h x y) P.weak (q.target.hom (q.point _) (q.point _)).fibrant.injective
    (p.from_agrees P) (q.from_agrees Q) (P.action_represents Q _)
    (Quotient.sound (Components.Path.step ⟨u,l,r⟩))

theorem detects :
    Pointwise (onPairs p q F g h x y) ↔ Pointwise (P.action Q (F.arr x y)) :=
  (local_criterion p q F g h x y).trans (P.action_criterion Q _).symm

end Comparison
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
