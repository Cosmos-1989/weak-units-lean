module
public import WeakUnits.GeneratorLiftTest

@[expose] public section

/-! # A relative extension operator and its naturality test -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {D : Cat} {B H B' H' K L : SetPre D} {I I' : Type} {z : D.Obj}
    {l : NatMap B H} {l' : NatMap B' H'} {t : I → H.obj z} {t' : I' → H'.obj z}
    {v : NatMap K L}
/-- An extension operator for the union of a lower skeleton and
the generating disks, with prescribed values after applying v. -/
structure Rule (l : NatMap B H) (t : I → H.obj z) (v : NatMap K L) where
  src : Part H
  membership : ∀ {x} (s : H.obj x), src.has s ↔
    (∃ a, l.app a = s) ∨ (∃ i, ∃ f : D.hom x z, H.res f (t i) = s)
  fill : Label src K → NatMap H L → NatMap H K
  boundary : ∀ a b {x} (s : H.obj x) h, (fill a b).app s = a.val s h
  prescribed : ∀ (a : Label src K) (b : NatMap H L),
    (∀ {x} (s : H.obj x) h, v.app (a.val s h) = b.app s) →
      ∀ {x} (s : H.obj x), v.app ((fill a b).app s) = b.app s

/-- Every commuting square of input data gives strictly commuting
extensions. Both the boundary labels and the prescribed map may vary. -/
def Rule.Natural (E : Rule l t v) (G : Rule l' t' v) (f : NatMap H H') : Prop :=
  ∃ m : ∀ {x} (s : H.obj x), E.src.has s → G.src.has (f.app s),
    ∀ (a : Label E.src K) (a' : Label G.src K) (b : NatMap H L) (b' : NatMap H' L),
      (∀ {x} (s : H.obj x) h, a.val s h = a'.val (f.app s) (m s h)) →
      (∀ {x} (s : H.obj x), b'.app (f.app s) = b.app s) →
      ∀ {x} (s : H.obj x), (E.fill a b).app s = (G.fill a' b').app (f.app s)

end WeakUnits.Theta.GlobularTest
