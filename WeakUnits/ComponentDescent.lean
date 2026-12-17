module
public import WeakUnits.CoreComponents

@[expose] public section

/-! # A criterion for strict descent on components -/
namespace WeakUnits.Theta.Support
open Site
variable {C : Cat}

/-- The target has discrete proper faces of every globe. Only on the
globes themselves is a hypothesis about component lifting needed. -/
theorem component_descent (S : Support C) (T : Pre C)
    (loc : ∀ (z : C.Obj) (A : Part (yo (C := C) z)),
      (∀ {x : C.Obj} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z), S.globe y ∧ S.inert b ∧ C.mul a b = f) →
          Exact T A (full _))
    (cells : ∀ x, S.globe x → Pasting.TrivialFibration (T.obj x).quotient)
    (faces : ∀ {x y} (f : C.hom x y), S.inert f → S.globe y → S.size x < S.size y →
      ∀ n, Function.Injective (@(T.obj x).quotient.app n)) :
    (∀ x, Pasting.TrivialFibration (T.obj x).quotient) ∧
    (∀ (z : C.Obj) (A : Part (yo (C := C) z)),
      (∀ {x : C.Obj} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z), S.globe y ∧ S.inert b ∧ C.mul a b = f) →
          UniqueOn T.pi A (full _)) := by
  have k : S.GlobularZero T := ⟨fun x g => @cells x g,faces⟩
  obtain ⟨t,h⟩ := k.strict (fun z => loc z _ (fun f => S.core_iff f))
  refine ⟨fun x => t x,?_⟩
  intro z A g
  have e : A = S.core z := Part.ext fun f => (g f).trans (S.core_iff f).symm
  exact e.symm ▸ h z

end WeakUnits.Theta.Support
