module
public import WeakUnits.Variable

@[expose] public section

/-! # Injective lifting for a coproduct indexed by horizontal sections -/
namespace WeakUnits.Theta.Variable
open Pasting
variable {C : Cat} {X : Site.SetPre C} {Y : Simp} {T : Pre C}
    {A B : Variable X Y} (h : A.Le B)
    (test : ∀ {x} (s : X.obj x), Vertical.Anodyne (A.part B s))

include test in
theorem tested (x : C.Obj) : VerticalTest ((inc h).val x) := by
  intro K Z W kan p
  let P (s : X.obj x) : Vertical.Partial (Vertical.box (A.part B s) W) K :=
    { val := fun t k => p.val (⟨s,t.1⟩,t.2)
        (k.imp_left (fun g => (image h ⟨s,t.1⟩).mpr g))
      nat := fun u t k => p.nat u (⟨s,t.1⟩,t.2)
        (k.imp_left (fun g => (image h ⟨s,t.1⟩).mpr g)) }
  have each (s : X.obj x) := test s kan (P s)
  refine ⟨fun t => (each t.1.1).choose (t.1.2,t.2),?_,?_⟩
  · intro m n u t
    exact (each t.1.1).choose_spec.1 u (t.1.2,t.2)
  intro n t k
  exact (each t.1.1).choose_spec.2 (t.1.2,t.2) (k.imp_left ((image h t.1).mp))

include h test in
theorem lift (fib : InjectiveFibrant T) (a : Family A T) :
    ∃ b : Family B T, ∀ {x n} (s : X.obj x) (t : Y.obj n) u v,
      (b.atSec s).val t v = (a.atSec s).val t u := by
  obtain ⟨b,e⟩ := fib (inc h) (mono h) (tested h test) a.pack
  refine ⟨unpack b,?_⟩
  intro x n s t u _
  exact congrArg (fun r : Transform A.total T => (r.val x).app (m := n) ⟨s,t,u⟩) e

end WeakUnits.Theta.Variable
