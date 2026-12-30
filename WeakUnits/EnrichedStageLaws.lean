module
public import WeakUnits.EnrichedStageUniqueness

@[expose] public section

/-! # The transported action respects identities and composition up to simultaneous homotopy -/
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
namespace Stages
variable (P : Display (built A)) (Q : Display (built B))
    (F : Functor A B)
theorem transport_id (u : (P.lifts P (onFunctor (Functor.id A))).obj 0) (x y : A.O) :
    Interval (Transform.id _) (transport P P (Functor.id A) u x y) := by
  apply (determined P P (Functor.id A) u x y _).mpr
  exact ((recursive (A.hom x y)).action_one.symm).post (evaluated P x y)

variable {C : Category n} (R : Display (built C)) (G : Functor B C)
    (u : (P.lifts Q (onFunctor F)).obj 0) (v : (Q.lifts R (onFunctor G)).obj 0)
    (w : (P.lifts R (onFunctor (F.seq G))).obj 0) (x y : A.O)

theorem paste {C : Theta.Cat} {I J K U V W : Pre C}
    (p : Transform I U) (q : Transform J V) (r : Transform K W)
    (f : Transform I J) (g : Transform J K) (h : Transform I K)
    (a : Transform U V) (b : Transform V W)
    (e : Related (p.thenMap a) (f.thenMap q)) (d : Related (q.thenMap b) (g.thenMap r))
    (s : Related h (f.thenMap g)) :
    Related (p.thenMap (a.thenMap b)) (h.thenMap r) :=
  ((e.post b).trans (d.pre f)).trans (s.symm.post r)

theorem hom_comp : Related (homArrow (F.seq G) x y)
    ((homArrow F x y).thenMap (homArrow G (F.obj x) (F.obj y))) :=
  (recursive (A.hom x y)).action_comp (recursive (B.hom (F.obj x) (F.obj y)))
    (recursive (C.hom (G.obj (F.obj x)) (G.obj (F.obj y)))) (F.arr x y) (G.arr (F.obj x) (F.obj y))

theorem transport_comp :
    Interval ((transport P Q F u x y).thenMap (transport Q R G v (F.obj x) (F.obj y)))
      (transport P R (F.seq G) w x y) := by
  apply (determined P R (F.seq G) w x y _).mpr
  exact paste (evaluated P x y) (evaluated Q (F.obj x) (F.obj y))
    (evaluated R (G.obj (F.obj x)) (G.obj (F.obj y))) (homArrow F x y)
    (homArrow G (F.obj x) (F.obj y)) (homArrow (F.seq G) x y)
    (transport P Q F u x y) (transport Q R G v (F.obj x) (F.obj y))
    (transport_square P Q F u x y) (transport_square Q R G v (F.obj x) (F.obj y))
    (hom_comp F G x y)

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
