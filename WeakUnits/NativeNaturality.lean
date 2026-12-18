module
public import WeakUnits.NativeMarkIso
public import WeakUnits.MarkedFunctorLaws

@[expose] public section

/-! # Strict naturality of realization along the comparison of positive nerves -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

open Cells.Native Cells.Native.FourNerve Realization

theorem square₄ : Image.Square U.nativeLevel₄ V.nativeLevel₄ p.transfer.top (onLast p.strict) :=
  Image.bottom p.transfer.top

theorem square₃ : Image.Square U.nativeLevel₃ V.nativeLevel₃ p.transfer.volumes (onThird p.strict) :=
  Image.up (M := U.D.select₃) (L := V.D.select₃) (p := p.strict.three)
    p.transfer.volumes (fun _ _ => rfl) p.square₄ (by decide)

theorem square₂ : Image.Square U.nativeLevel₂ V.nativeLevel₂ p.transfer.planes (onSecond p.strict) :=
  Image.up (M := U.D.select₂) (L := V.D.select₂) (p := p.strict.two)
    p.transfer.planes p.transfer.grid_eq p.square₃ (by decide)

theorem square₁ : Image.Square U.nativeLevel₁ V.nativeLevel₁ p.transfer.lines (onFirst p.strict) :=
  Image.up (M := U.D.select₁) (L := V.D.select₁) (p := p.strict.one)
    p.transfer.lines p.transfer.word_eq p.square₂ (by decide)

theorem square₀ : Image.Square U.nativeLevel₀ V.nativeLevel₀ p.transfer.base (onAll p.strict) :=
  Image.up (M := U.D.select₀) (L := V.D.select₀) (p := onObjects p.strict.obj)
    p.transfer.base (fun _ => p.transfer.point_map) p.square₁ (by decide)

theorem forward_square :
    U.forward.seq p.positive = (onNerve p.strict).seq V.forward :=
  Mor.ext fun _ _ t => Subtype.ext (p.square₀ (a := PUnit.unit) t)

theorem iso_square (e : StrictMap.Unital p.strict) :
    U.isoTo.thenMap (p.realized e) = (action e).thenMap V.isoTo :=
  (send_comp _ _).symm.trans ((congrArg send (show U.outward.seq (p.marked e) =
    (FourNerve.marked e).seq V.outward from Marking.Hom.ext p.forward_square)).trans
    (send_comp _ _))
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
