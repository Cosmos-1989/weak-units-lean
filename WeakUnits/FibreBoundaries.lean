module
public import WeakUnits.ZeroBoundary
public import WeakUnits.FibreLifting

@[expose] public section

/-! # From lifting above a skeleton to filling in every strict fibre -/

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
variable {p : Map X Y}

open Arc (fibre)
open Lifting (Square move deform)
variable {r : Nat}

theorem Higher.fibres (h : Higher r p) (y : Y.obj 0) : FillAbove r (fibre p y).toSimp := by
  intro n d a
  let b : PartialMap (full (simplex n)) Y :=
    ⟨fun _ _ => Y.constant y _,fun u _ _ => (Y.constant_natural y u).symm⟩
  obtain ⟨v,w,l⟩ := h n d (a.post (fibre p y).incl) b
    (PartialMap.ext fun t g => (a.val t g).property)
  exact ⟨⟨fun t g => ⟨v.val t g,val_eq l t g⟩,fun u t g => Subtype.ext (v.natural u t g)⟩,
    PartialMap.ext fun t g => Subtype.ext (val_eq w t g)⟩

theorem higher_of_fibres (k : KanFibration p) (h : ∀ y, FillAbove r (fibre p y).toSimp) :
    Higher r p := by
  intro n d u b w
  suffices Square p (attachBoundary n) b from this u w
  apply move k 1 0 (deform b)
  intro a e
  let y := b.val (Arrow.pick 0) trivial
  have c {m} (t : Arrow m n) : (Track.along (deform b) 0).val t trivial = Y.constant y m :=
    b.natural (Arrow.drop m) (Arrow.pick 0) trivial
  let s : PartialMap (boundary n) (fibre p y).toSimp :=
    ⟨fun t g => ⟨a.val t g,(val_eq e t g).trans (c t)⟩,
      fun v t g => Subtype.ext (a.natural v t g)⟩
  obtain ⟨z,l⟩ := h y n d s
  exact ⟨z.post (fibre p y).incl,PartialMap.ext fun t g => congrArg Subtype.val (val_eq l t g),
    PartialMap.ext fun t g => Eq.trans (z.val t g).property (c t).symm⟩

theorem fibres_iff (k : KanFibration p) : Higher r p ↔ ∀ y, FillAbove r (fibre p y).toSimp :=
  ⟨fun h => h.fibres,higher_of_fibres k⟩

theorem zero_fibres (k : KanFibration p) :
    Higher 2 p ↔ ∀ y, Truncated (fibre p y).toSimp :=
  (fibres_iff k).trans (forall_congr' fun y => (zero_iff (Over.kan p k y)).symm)

end Skeleta
end WeakUnits.Pasting
