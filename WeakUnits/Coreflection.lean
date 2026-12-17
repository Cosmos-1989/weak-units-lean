module
public import WeakUnits.NerveComparison
public import WeakUnits.TamsamaniTransfer

@[expose] public section

/-!
# Full subcategories containing a functorial resolution

Let R be a relative endofunctor equipped with a natural weak comparison
R → id. If its objects lie in a full subcategory, the same comparison
restricts to that subcategory. This yields inverse equivalences of ordinary
localizations and natural zigzags between the actual relative functors.
When weak arrows compose, the relative nerves have explicit bisimplicial
homotopies. No universal property of the counit as a coreflection is assumed.
-/
namespace WeakUnits.Coreflection

open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Rezk WeakUnits.Tamsamani
universe u v w z

variable (C : Ordinary.Relative.{u,v}) (P : C.Obj → Prop)

/-- The induced marking on a full subcategory. -/
def full : Ordinary.Relative.{u,v} where
  Obj := {x : C.Obj // P x}
  Hom x y := C.Hom x.val y.val
  one x := C.one x.val
  mul f g := C.mul f g
  left f := C.left f
  right f := C.right f
  assoc f g h := C.assoc f g h
  weak f := C.weak f

def incl : RelFun (full C P) C where
  obj x := x.val
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ e := e

variable (R : RelFun C C) (h : ∀ x, P (R.obj x))

/-- The endofunctor with codomain restricted to the specified objects. -/
def resolveInto : RelFun C (full C P) where
  obj x := ⟨R.obj x, h x⟩
  map f := R.map f
  one x := R.one x
  mul f g := R.mul f g
  weak f w := R.weak f w

variable (ε : Leg (restrict R (fun _ => True)) (restrict (.identity C) (fun _ => True)))

def sourceLeg (K : Edge (full C P) → Prop) :
    Leg (restrict ((incl C P).follow (resolveInto C P R h)) K)
      (restrict (.identity (full C P)) K) where
  atObj x := ε.atObj x.val
  we x := ε.we x.val
  square e _ := ε.square ⟨_,_,e.arrow⟩ trivial

def targetLeg (K : Edge C → Prop) :
    Leg (restrict ((resolveInto C P R h).follow (incl C P)) K)
      (restrict (.identity C) K) where
  atObj x := ε.atObj x
  we x := ε.we x
  square e _ := ε.square e trivial

include ε in
theorem source_chain :
    NaturalChain ((incl C P).follow (resolveInto C P R h)) (.identity (full C P)) :=
  .step (sourceLeg C P R h ε _)

include ε in
theorem target_chain :
    NaturalChain ((resolveInto C P R h).follow (incl C P)) (.identity C) :=
  .step (targetLeg C P R h ε _)

include R h ε in
theorem ordinary : Ordinary.Equivalence (incl C P).induced :=
  ordinary_comparison (incl C P) (resolveInto C P R h)
    (fun _ => .rev (.step (sourceLeg C P R h ε _))) (target_chain C P R h ε).rev.global

include ε in
theorem ordinary_inverse : Ordinary.Equivalence (resolveInto C P R h).induced :=
  ordinary_comparison (resolveInto C P R h) (incl C P)
    (fun _ => .rev (.step (targetLeg C P R h ε _))) (source_chain C P R h ε).rev.global

theorem full_laws (laws : WeakLaws C) : WeakLaws (full C P) where
  compose f g := laws.compose f g
  cancel f g := laws.cancel f g

section Homotopies

/-- Endpoints are in execution order, so this also covers a comparison
from a composite to the identity. -/
structure VerticalHomotopy {X : Space.{u} 1} {Y : Space.{v} 1} (a b : Hom X Y) where
  hom : Hom (Transfer.cylinder X) Y
  start : ∀ {p k} (x : X.pt p k), hom.app (p := p) (k := k)
    ((Delta.drop k).comp (Delta.point 0),x) = a.app x
  finish : ∀ {p k} (x : X.pt p k), hom.app (p := p) (k := k)
    ((Delta.drop k).comp (Delta.point 1),x) = b.app x

variable {D : Ordinary.Relative.{w,z}} {F G : RelFun D D}
  (L : Leg (restrict F (fun _ => True)) (restrict G (fun _ => True)))

def actOnGrid {J K : Thin} (A : Grid D J K) :
    Transformation (send F A).val (send G A).val where
  atPos s i := L.atObj (A.val.atPos s i)
  weak _ _ := L.we _
  natural a b := L.square ⟨_,_,A.val.act a b⟩ trivial

/-- A weak natural transformation gives a homotopy on all string
degrees simultaneously, including both sets of degeneracies. -/
def bisimplicial (laws : WeakLaws D) : VerticalHomotopy (nerveMap F) (nerveMap G) where
  hom := {
    app x := prism (A := send F x.2) (B := send G x.2) laws (actOnGrid L x.2)
      (same _) (thenMap (ordinalMap x.1) time)
    nat _ _ _ := rfl }
  start _ := rfl
  finish _ := rfl

end Homotopies

include R h ε in
theorem nerve_equivalence (laws : WeakLaws C) :
    Nonempty (VerticalHomotopy
      ((nerveMap (incl C P)).comp (nerveMap (resolveInto C P R h))) (Hom.id _)) ∧
    Nonempty (VerticalHomotopy
      ((nerveMap (resolveInto C P R h)).comp (nerveMap (incl C P))) (Hom.id _)) :=
  ⟨⟨bisimplicial (sourceLeg C P R h ε _) (full_laws C P laws)⟩,
   ⟨bisimplicial (targetLeg C P R h ε _) laws⟩⟩

end WeakUnits.Coreflection
