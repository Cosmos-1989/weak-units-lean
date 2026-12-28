module
public import Geometry.DiscreteWeakTest
public import Geometry.DiagramsOfModels
public import WeakUnits.SphericalTop

@[expose] public section

/-! # Sphere tests on each strict top fibre and each iterated hom space -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Positive.Rect.Multi (Fold TopHoms)
noncomputable section
variable {n : ℕ} {A : Full (theta n)} {U : Pre (product n)}

/-- In dimension zero there is a single test object, the space itself. -/
def atTop (Q : SSet.{0} → Prop) {n} (A : Full (theta n)) : Prop :=
  match n,A with
  | 0,F => Q (F.obj (op ()))
  | n+1,F => ∀ p, Q (fixed F (topRim n) p : SSet)

def inHoms (Q : SSet.{0} → Prop) {n} (V : Pre (product n)) : Prop :=
  match n,V with
  | 0,U => Q (diagram (U.obj ()))
  | n+1,U => ∀ z : Direct.Pair (C := product n) U, inHoms Q (n := n) (Direct.hom U z)

theorem on_fibres (h : Fibrant A) :
    atTop (fun K => SSet.KanComplex K) A := by
  have k : InjectiveFibrant (read A) := (fibrant_iff A).mp h
  cases n with
  | zero => exact Small.kan_iff.mpr (object_kan k ())
  | succ n => exact fun p => Small.kan_iff.mpr ((topRim n).fibre_kan k p)

theorem top_characterization (h : Fibrant A) {Q : SSet.{0} → Prop}
    (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    Truncated A ↔ atTop Q A := by
  have k := on_fibres h
  cases n with
  | zero => exact e k
  | succ n => exact forall_congr' fun p => e (k p)

theorem hom_characterization (h : InjectiveFibrant U) {Q : SSet.{0} → Prop}
    (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    TopHoms U ↔ inHoms Q U := by
  induction n with
  | zero =>
    exact (Small.zero_iff (diagram (U.obj ()))).symm.trans
      (e (Small.kan (object_kan h ())))
  | succ n ih => exact forall_congr' fun z => ih (Tuple.injective h z)

theorem direct_characterization (h : Direct.Iterated n U) {Q : SSet.{0} → Prop}
    (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    Direct.TopDiscrete n U ↔ inHoms Q U :=
  let f := (Direct.iterated_iff U).mp h
  (Direct.topDiscrete_iff f).trans (hom_characterization f.injective e)

end
end WeakUnits.Geometry.Sites
