module
public import WeakUnits.LevelCriterion

@[expose] public section

/-! # Induction over the homs in a comparison of labelled globular levels -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

open Theta.Positive.Outer (CompleteSegal ob)
open Theta.Positive.Realization (Pointwise)
open Pasting (Simp SimpIso HEquiv)
namespace Model
noncomputable section
variable {D : Type} {S' : Signature D d} {A : Layer S} {A' : Layer S'}
    {φ : FaceMap S S'} (p : Step φ A A')

namespace Level
open Outer.Action (hom)
variable {L : Layer A.next} {L' : Layer A'.next}
    {U : Level A (n+1)} {V : Level A' (n+1)}
    {Y : Level L n} {Z : Level L' n}
    {p : Step φ A A'} {q : Step p.next L L'}

abbrev Room (U : Level A (n+1)) (e : A.Ends) :=
  hom (C := theta n) (U.target e.wall) (U.label _ e.src) (U.label _ e.tgt)

def Fibres (U : Level A (n+1)) (Y : Level L n) :=
  ∀ e x, SimpIso ((Y.target e).obj x) ((U.Room e).obj x)

variable (u : U.Fibres Y) (v : V.Fibres Z)
    (f : Arrow U V p) (g : Arrow Y Z q)

def Commutes :=
  ∀ e x m (t : ((Y.target e).obj x).obj m),
    ((f e.wall).val (susp x)).app (((u e x).to.app t).val) =
      ((v (p.next.map e) x).to.app (((g e).val x).app t)).val

open Outer.DK

theorem iff_at {P Q : Pre (theta (n+1))} (r : Transform P Q)
    {a b : (ob (C := theta n) P).obj 0} {a' b' : (ob (C := theta n) Q).obj 0}
    (i : sends r a = a') (j : sends r b = b') (x : (theta n).Obj)
    {K L : Simp} (l : SimpIso K ((hom P a b).obj x))
    (s : SimpIso L ((hom Q a' b').obj x)) (t : Pasting.Map K L)
    (e : ∀ m (z : K.obj m), (r.val (susp x)).app (l.to.app z).val = (s.to.app (t.app z)).val) :
    HEquiv ((onHom r a b).val x) ↔ HEquiv t := by
  subst a' b'
  have h : l.to.thenMap ((onHom r a b).val x) = t.thenMap s.to :=
    Pasting.Map.ext fun z => Subtype.ext (e _ z)
  constructor
  · intro w
    exact HEquiv.cancel_right (.of_iso s) (h ▸ (HEquiv.of_iso l).comp w)
  intro w
  exact HEquiv.cancel_left (.of_iso l) (h.symm ▸ w.comp (.of_iso s))

theorem full_iff (s : U.Onto) (h : Preserves f) (c : Commutes u v f g) :
    (∀ a, FullyFaithful (C := theta n) (f a)) ↔ Equivalence g := by
  constructor
  · intro k e x
    exact (iff_at (f e.wall) (h _ e.src) (h _ e.tgt) x
      (u e x) (v _ x) ((g e).val x) (c e x)).mp (k _ _ _ x)
  intro k a x y z
  obtain ⟨l,rfl⟩ := s a x
  obtain ⟨r,rfl⟩ := s a y
  let e : A.Ends := ⟨a,l,r⟩
  exact (iff_at (f a) (h _ l) (h _ r) z (u e z) (v _ z) ((g e).val z) (c e z)).mpr (k e z)

theorem advance {R : Parallel A'} (k : U.Complete) (m : V.Complete)
    (s : U.Onto) (t : V.Onto) (d : V.Detects R)
    (h : Preserves f) (c : Commutes u v f g) :
    Equivalence f ↔ p.OntoMod R ∧ Equivalence g := by
  rw [← onto_iff f s t d h,← full_iff u v f g s h c]
  exact ⟨fun w => ⟨fun a => ((criterion _ (k a) (m _)).mp (w a)).1,
    fun a => ((criterion _ (k a) (m _)).mp (w a)).2⟩,
    fun w a => (criterion _ (k a) (m _)).mpr ⟨w.1 a,w.2 a⟩⟩
end Level

end
end Model
end WeakUnits.Cells
