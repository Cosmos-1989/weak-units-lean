module
public import WeakUnits.EnrichedStageProjection

@[expose] public section

/-! # Transport the action on mapping objects along the comparison to recursive realization -/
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
open RealizedProduct (Inverse)

def reverseHom (x y : A.O) : Inverse (backHom P x y) :=
  RealizedProduct.inverse ((replacement P).target.hom ((replacement P).point x)
    ((replacement P).point y)).fibrant.injective
    ((stage P).target.hom ((stage P).point x) ((stage P).point y)).fibrant.injective
    (back_equiv P x y)

abbrev evaluated (x y : A.O) := (stage P).fromDisplay (recursive (A.hom x y))
abbrev through (x y : A.O) := (replacement P).fromDisplay (recursive (A.hom x y))

theorem reverse_agrees (x y : A.O) :
    Related ((evaluated P x y).thenMap (reverseHom P x y).map) (through P x y) :=
  ((back_natural P x y).symm.post (reverseHom P x y).map).trans
    (Related.pre (r := (backHom P x y).thenMap (reverseHom P x y).map)
      (s := Transform.id _) (reverseHom P x y).left (through P x y))

variable (u : (P.lifts Q (onFunctor F)).obj 0) (x y : A.O)

def transport : Transform ((stage P).targetHom x y) ((stage Q).targetHom (F.obj x) (F.obj y)) :=
  ((reverseHom P x y).map.thenMap (onHom P Q F u x y)).thenMap (backHom Q (F.obj x) (F.obj y))

abbrev homArrow (F : Functor A B) (x y : A.O) :=
  (recursive (A.hom x y)).action (recursive (B.hom (F.obj x) (F.obj y))) (F.arr x y)

theorem transport_square :
    Related ((evaluated P x y).thenMap (transport P Q F u x y))
      ((homArrow F x y).thenMap (evaluated Q (F.obj x) (F.obj y))) := by
  have a := (reverse_agrees P x y).post (onHom P Q F u x y)
  have b := (a.trans (Theta.Direct.Interval.related (hom_action P Q F u x y))).post
    (backHom Q (F.obj x) (F.obj y))
  exact b.trans ((back_natural Q (F.obj x) (F.obj y)).pre (homArrow F x y))

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
