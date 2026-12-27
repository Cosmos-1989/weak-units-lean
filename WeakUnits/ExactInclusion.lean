module
public import WeakUnits.TruncatedComparisons

@[expose] public section

/-! # The height inclusions identify all sections on lower shapes -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Collapse
open Diagram Levels
noncomputable section
variable {A B : Four.{0}} {n d k : Nat}

namespace Moving
variable {C : Type} {S : Signature C d} {U : Layer S}

def Exact {N : System S (site n)} {M : System S (site (n+1))}
    (i : Moving (Reduction.top n).i (FaceMap.ident _) N M) : Prop :=
  ∀ x a, Function.Injective ((i.atShape x).val a) ∧
    Function.Surjective ((i.atShape x).val a)

theorem pin_exact (h : d < 4) (K : System U.next (site 0)) :
    Exact (pin h K) := by
  intro x a
  cases x
  exact ⟨fun _ _ e => congrArg (fun s : Native.String K a (Theta.Strings.pt (theta 0)) =>
    s.node 0 (Nat.le_refl _)) e,fun s => ⟨_,Native.String.point_empty s⟩⟩

theorem Exact.step {N : System U.next (site n)} {M : System U.next (site (n+1))}
    {i : Moving (Reduction.top n).i (Step.ident U).next N M} (e : Exact i) (h : d < 4) :
    Exact (n := n+1) (N := grow h N) (M := grow h M) (i.step (p := Step.ident U) h) := by
  intro X a
  constructor
  · rintro ⟨v,r⟩ ⟨w,s⟩ b
    have p : v = w := congrArg Native.String.node b
    subst w
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro j
    apply heq_of_eq
    apply (e (Shape.slot X j) _).1
    exact congrFun (eq_of_heq (Native.String.mk.inj b).2) j
  intro v
  let y : Native.String M a ((Reduction.top n).i.onShape X) := v
  let t := fun j : Fin (Shape.len X) => (e (Shape.slot X j) _).2 (y.cell j)
  exact ⟨⟨y.node,fun j => (t j).choose⟩,Native.String.ext (fun _ _ => rfl)
    (fun j => heq_of_eq (t j).choose_spec)⟩

end Moving

namespace Levels

theorem exact₀ (A : Four.{0}) : Moving.Exact (step₀ A) :=
  Moving.pin_exact (by decide) _

theorem exact₁ (A : Four.{0}) : Moving.Exact (step₁ A) :=
  (Moving.pin_exact (U := A.one) (by decide) (constant A.two (site 0))).step (by decide)

theorem exact₂ (A : Four.{0}) : Moving.Exact (step₂ A) :=
  ((Moving.pin_exact (U := A.two) (by decide) (AtThree.last A)).step (by decide)).step (by decide)

theorem exact₃ (A : Four.{0}) : Moving.Exact (step₃ A) :=
  (((Moving.pin_exact (U := A.three) (by decide) (FourNerve.last A)).step
    (by decide)).step (by decide)).step (by decide)

end Levels

end
end WeakUnits.Cells.Native
