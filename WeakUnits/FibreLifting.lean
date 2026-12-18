module
public import WeakUnits.MoveSquare
public import WeakUnits.MapsOnFibres

@[expose] public section

/-! # Triviality of a simplicial fibration tested over individual vertices of a second fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Lifting
open Track
variable {p : Map X Y} {q : Map Y Z} {i : Below U V}

open Arc (fibre)

def shrink (u : Arrow m n) (t : Arrow m 1) : Arrow m n where
  atV i h := if t.atV i h = 0 then 0 else u.atV i h
  bound i h := by split; exact Nat.zero_le _; exact u.bound _ _
  mono i j h g v := by
    have := u.mono _ _ h g v
    have := t.mono _ _ h g v
    split <;> split <;> omega

def deform (b : PartialMap (full (simplex n)) Z) :
    PartialMap (line (full (simplex n))) Z where
  val t _ := b.val (shrink t.1 t.2) trivial
  natural u t _ := b.natural u (shrink t.1 t.2) trivial

theorem constant (k : KanFibration p) (h : KanFibration q)
    (c : ∀ n (z : Z.obj 0) (b : PartialMap (full (simplex n)) Y),
       (∀ {m} (u : Arrow m n), q.app (b.val u trivial) = Z.constant z m) →
       Square p (Skeleta.attachBoundary n) b) :
    TrivialFibration p := by
  apply Skeleta.trivial_iff.mpr
  intro n a b e
  suffices Square p (Skeleta.attachBoundary n) b from this a e
  apply slide k h (deform (b.post q)) rfl
  intro v r
  apply c n ((b.post q).val (Arrow.pick 0) trivial)
  intro m u
  exact (val_eq r u trivial).trans ((b.post q).natural (Arrow.drop m) (Arrow.pick 0) trivial)

def onFibre (p : Map X Y) (q : Map Y Z) (z : Z.obj 0) :
    Map (fibre (p.thenMap q) z).toSimp (fibre q z).toSimp where
  app t := ⟨p.app t.val,t.property⟩
  natural u t := Subtype.ext (p.natural u t.val)

theorem fibres (k : KanFibration p) (h : KanFibration q)
    (c : ∀ z, TrivialFibration (onFibre p q z)) : TrivialFibration p := by
  apply constant k h
  intro n z b v a e
  let r : PartialMap (Skeleta.boundary n) (fibre (p.thenMap q) z).toSimp :=
    ⟨fun t g => ⟨a.val t g,(congrArg q.app (val_eq e t g)).trans (v t)⟩,
      fun u t g => Subtype.ext (a.natural u t g)⟩
  let s : PartialMap (full (simplex n)) (fibre q z).toSimp :=
    ⟨fun t _ => ⟨b.val t trivial,v t⟩,fun u t d => Subtype.ext (b.natural u t d)⟩
  obtain ⟨w,l,d⟩ := c z (Skeleta.attachBoundary n) r s
    (PartialMap.ext fun t g => Subtype.ext (val_eq e t g))
  exact ⟨w.post (fibre (p.thenMap q) z).incl,
    PartialMap.ext fun t g => congrArg Subtype.val (val_eq l t g),
    PartialMap.ext fun t g => congrArg Subtype.val (val_eq d t g)⟩

end Lifting
end WeakUnits.Pasting
