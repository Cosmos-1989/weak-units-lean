module
public import WeakUnits.ReplacementLocalizations
public import WeakUnits.DiagramCylinder

@[expose] public section

/-! # A common fibrant target and a retraction for a pointwise equivalence of models -/
namespace WeakUnits.Theta.Positive.Comparisons
open Site Entire SmallObject
open WeakUnits.Pasting (Map Simp HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B T : Pre C} (P : Theory M)

structure Cylinder (M : Pre C → Prop) (p : Transform A B) where
  obj : Pre C
  model : M obj
  inc : Transform A obj
  cap : Transform B obj
  back : Transform obj B
  mono : SmallObject.Mono inc
  mono_cap : SmallObject.Mono cap
  weak : Theory.Pointwise inc
  weak_cap : Theory.Pointwise cap
  leg : inc.thenMap back = p
  section_eq : cap.thenMap back = Transform.id B

theorem attach {f : Transform A T} (h : M A) (w : Theory.Pointwise f) :
    SmallObject.Mono f → SmallObject.Mono (f.thenMap (P.unit T)) ∧
      Theory.Pointwise (f.thenMap (P.unit T)) := by
  intro i
  refine ⟨fun x k => (P.mono T x k).comp (i x k),?_⟩
  apply (P.local_iff h (P.model T)).mp
  exact fun R k => (P.unit_local T R k).comp (P.of_pointwise w R k)

def build {p : Transform A B} (h : M A) (k : M B) (w : Theory.Pointwise p) :
    Cylinder M p := by
  let a := asMor p
  let T := diagram a.tubeDiagram
  let s : Transform A T := transform a.front
  let t : Transform B T := transform a.back
  let r : Transform T B := transform a.retract
  have ws := attach P (f := s) h (Mor.Weak.front (f := a) w) a.front_mono
  have wt := attach P (f := t) k a.back_weak a.back_mono
  have z := Theory.extends_of_trivial (P.universal T k) r
  let v := z.choose
  have e : (P.unit T).thenMap v = r := z.choose_spec
  exact ⟨P.obj T,P.model T,s.thenMap (P.unit T),t.thenMap (P.unit T),v,
    ws.1,wt.1,ws.2,wt.2,congrArg s.thenMap e,congrArg t.thenMap e⟩

theorem Cylinder.projects {p : Transform A B} (R : Cylinder M p) :
    Theory.Pointwise R.back := fun x => HEquiv.cancel_left (R.weak_cap x)
  (HEquiv.transport (.of_eq (congrArg (fun f => Transform.val f x) R.section_eq).symm)
    ⟨Pasting.identity _,.refl _,.refl _⟩)

end
end WeakUnits.Theta.Positive.Comparisons
