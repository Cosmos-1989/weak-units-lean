module
public import WeakUnits.GlobeTransport
public import WeakUnits.WreathRealization

@[expose] public section

/-! # Changing the labelled target without changing the cell quotients -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells Collapse.Wreath Outer
namespace GlobeLabels
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}

/-- Transport all five assignments, recomputing the hom fibres over
the images of both endpoints at every step. -/
def along {X Y : (spaces 4).Obj} {U : Four.{0}}
    (l : GlobeLabels U X.val) (f : (spaces 4).Hom X Y) (w : (spaces 4).weak f) :
    GlobeLabels U Y.val :=
  let e₀ : Comparison (B := PUnit) (n := 4) (fun _ => X.val) (fun _ => Y.val) :=
    ⟨fun _ => f,fun _ => ((models_iff _).mp X.property).1,
      fun _ => ((models_iff _).mp Y.property).1,
      fun _ => (weak_iff (X := X) (Y := Y) f).mp w⟩
  let e₁ := e₀.inside l.l₀
  let e₂ := e₁.inside l.l₁
  let e₃ := e₂.inside l.l₂
  let e₄ := e₃.inside l.l₃
  { l₀ := e₀.push l.l₀
    l₁ := e₁.push l.l₁
    l₂ := e₂.push l.l₂
    l₃ := e₃.push l.l₃
    l₄ := e₄.push l.l₄
    r₀ := e₀.reads l.r₀
    r₁ := e₁.reads l.r₁
    r₂ := e₂.reads l.r₂
    r₃ := e₃.reads l.r₃
    r₄ := e₄.reads l.r₄ }

end GlobeLabels
end
end WeakUnits.Theta.Direct
