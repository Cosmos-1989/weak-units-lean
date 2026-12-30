module
public import WeakUnits.EnrichedStageTransport

@[expose] public section

/-! # The action on hom objects is independent of every lift and detects the local equivalences -/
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
variable (u v : (P.lifts Q (onFunctor F)).obj 0) (x y : A.O)

theorem determined (p : Transform ((stage P).targetHom x y)
    ((stage Q).targetHom (F.obj x) (F.obj y))) :
    Interval p (transport P Q F u x y) ↔
      Related ((evaluated P x y).thenMap p)
        ((homArrow F x y).thenMap (evaluated Q (F.obj x) (F.obj y))) := by
  have k : InjectiveFibrant ((stage Q).targetHom (F.obj x) (F.obj y)) :=
    ((stage Q).target.hom ((stage Q).point _) ((stage Q).point _)).fibrant.injective
  have e := (stage P).from_equiv (x := x) (y := y) (recursive (A.hom x y))
  rw [Theta.Direct.Interval.iff_related k]
  exact ⟨fun d => (d.pre (evaluated P x y)).trans (transport_square P Q F u x y),
    fun d => (Entire.into_equiv e k).one (d.trans (transport_square P Q F u x y).symm)⟩

theorem independent :
    Interval (transport P Q F u x y) (transport P Q F v x y) :=
  (determined P Q F v x y _).mpr (transport_square P Q F u x y)

theorem local_dk : Pointwise (transport P Q F u x y) ↔ (F.arr x y).read.DK := by
  rw [← (recursive (A.hom x y)).action_criterion (recursive (B.hom (F.obj x) (F.obj y))) (F.arr x y)]
  have a := (stage P).from_equiv (x := x) (y := y) (recursive (A.hom x y))
  have b := (stage Q).from_equiv (x := F.obj x) (y := F.obj y) (recursive (B.hom (F.obj x) (F.obj y)))
  have s := Rect.Direct.component (p := (evaluated P x y).thenMap (transport P Q F u x y))
    (q := (homArrow F x y).thenMap (evaluated Q (F.obj x) (F.obj y))) (transport_square P Q F u x y)
  exact ⟨fun e t => HEquiv.cancel_right (b t) (HEquiv.transport (s t) ((a t).comp (e t))),
    fun e t => HEquiv.cancel_left (a t) (HEquiv.transport (s t).symm ((e t).comp (b t)))⟩

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
