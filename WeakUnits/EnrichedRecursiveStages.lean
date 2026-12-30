module
public import WeakUnits.EnrichedDisplayNaturality

@[expose] public section

/-! # Named objects and recursively realized homs at every stage of completion -/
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
def stage : Comparison A P.obj := ⟨P.compare,P.complete,P.weak⟩
def replacement : Comparison A P.replacement.obj :=
  ⟨P.replacement.inc,P.replacement.complete,P.replacement.weak⟩

abbrev recursiveStage (C : Category n) := stage (recursive (built C))

abbrev point (C : Category n) := (recursiveStage C).point

theorem covers (C : Category n) :
    Dense (C := theta n) (X := (recursive (built C)).obj) (point C) :=
  (recursiveStage C).covers

abbrev hom (C : Category n) (x y : C.O) :=
  Outer.Action.hom (C := theta n) (recursive (built C)).obj (point C x) (point C y)

def compare (C : Category n) (x y : C.O) :
    Transform (recursive (C.hom x y)).obj (hom C x y) :=
  (recursiveStage C).fromDisplay (recursive (C.hom x y))

theorem equivalence (C : Category n) (x y : C.O) : Pointwise (compare C x y) :=
  (recursiveStage C).from_equiv (recursive (C.hom x y))

theorem restriction (C : Category n) (x y : C.O) :
    Related ((recursive (C.hom x y)).compare.thenMap (compare C x y))
      ((recursiveStage C).compare x y) :=
  (recursiveStage C).from_agrees (recursive (C.hom x y))

variable (u : (P.lifts Q (onFunctor F)).obj 0)

abbrev lift : Transform P.replacement.obj Q.replacement.obj := Transform.forget u.val.snd

theorem commutes :
    (replacement P).map.thenMap (lift P Q F u) =
    (onFunctor F).send.thenMap (replacement Q).map := by
  have t : u.val.fst = onFunctor F := u.property
  exact (congrArg Transform.forget u.val.meet).symm.trans
    (congrArg (fun g => (Globular.Arrow.send g).thenMap Q.replacement.inc) t)

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
