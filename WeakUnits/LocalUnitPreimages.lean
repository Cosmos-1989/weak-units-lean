module
public import WeakUnits.LocalEquivalence

@[expose] public section

/-! # Detecting unit preservation from preimages of identity classes -/
namespace WeakUnits.Cells
universe u
namespace Step
open StrictMap
variable {B C : Type u} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Layer S} {X' : Layer T}
    {Y : Layer X.next} {Y' : Layer X'.next} {i : Fin w} {h : i.val = d}
    {R : Parallel Y} {R' : Parallel Y'}
    {p : Step f X X'} {q : Step p.next Y Y'}
noncomputable section
/-- At every image object, the class of a weak unit is hit by
an endomorphism. No unit test is made on that endomorphism. -/
def HitsUnits (p : Step f X X') (q : Step p.next Y Y')
    (E : Parallel Y') (b : ∀ a (x : X'.X a), Hom Y' x x → Prop) : Prop :=
  ∀ a (x : X.X a), ∃ s : Hom Y x x, ∃ t : Hom Y' (p.val a x) (p.val a x),
    b _ _ t ∧ E _ (p.onHom q s) t

theorem acts_of_related (J : Input Y' i h R') {a} {x : X'.X a}
    {s t : Hom Y' x x} (e : R' _ s t) (b : Acts Y' i h R' t) : Acts Y' i h R' s := by
  apply (J.acts_iff s).mpr
  exact Eq.trans (Quotient.sound e) ((J.acts_iff t).mp b)

theorem keeps_iff_hits (I : Input Y i h R) (J : Input Y' i h R')
    (res : q.Respects R R') {E : Parallel Y'}
    {b : ∀ a (x : X'.X a), Hom Y' x x → Prop} (l : E = R')
    (k : ∀ a (x : X'.X a) (t : Hom Y' x x), b a x t ↔ Acts Y' i h R' t) :
    Keeps p q i h R R' ↔ HitsUnits p q E b := by
  subst E
  constructor
  · intro u a x
    obtain ⟨s,w⟩ := I.units a x
    exact ⟨s,p.onHom q s,(k _ _ _).mpr (u a x s w),(J.congr.eqv _).refl _⟩
  · intro v
    apply p.sendsUnits_of_lift q J res
    intro a x
    obtain ⟨s,t,j,e⟩ := v a x
    exact ⟨s,acts_of_related J e ((k _ _ _).mp j)⟩

end
end Step
end WeakUnits.Cells
