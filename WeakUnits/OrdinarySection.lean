module
public import WeakUnits.SpanCriterion

@[expose] public section

/-! # A right inverse on the localization of words from the global zigzag alone -/
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
    (F : RelFun C D) (Q : RelFun D C)

/-- The global zigzag gives a natural isomorphism on all localized
words. The section is faithful and the realization is full between
objects in its image. -/
theorem ordinary_section (big : GlobalTest F Q) :
    (∃ p : ∀ a, Iso D.loc a (F.induced.obj (Q.induced.obj a)),
      ∀ {a b} (f : D.loc.Hom a b), D.loc.mul f (p b).to =
        D.loc.mul (p a).to (F.induced.map (Q.induced.map f))) ∧
    EssentiallySurjective F.induced ∧
    (∀ a b, Function.Injective (Q.induced.map (a := a) (b := b))) ∧
    ∀ a b, Function.Surjective (F.induced.map (a := Q.obj a) (b := Q.obj b)) := by
  obtain ⟨p⟩ := big.bridge
  have nat {a b} (t : D.loc.Hom a b) :
      D.loc.mul t (p.iso b).to = D.loc.mul (p.iso a).to
        (F.induced.map (Q.induced.map t)) := by
    induction t using Quotient.inductionOn with | _ f =>
    exact through_word Q F p f (fun _ _ => trivial)
  refine ⟨⟨p.iso,nat⟩,fun a => ⟨Q.obj a,⟨p.iso a⟩⟩,?_,?_⟩
  · intro a b x y e
    exact (p.iso b).cancel ((nat x).trans ((congrArg (fun t =>
      D.loc.mul (p.iso a).to (F.induced.map t)) e).trans (nat y).symm))
  intro a b t
  obtain ⟨f,w⟩ := conjugate (fun a => F.induced.obj (Q.induced.obj a))
    (fun x => F.induced.map (Q.induced.map x)) p.iso nat (a := a) (b := b) t
  exact ⟨Q.induced.map f,w⟩

end WeakUnits.Ordinary
