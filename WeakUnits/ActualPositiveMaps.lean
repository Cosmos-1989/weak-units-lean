module
public import WeakUnits.IndexedGenerators
public import WeakUnits.CoreTests
public import WeakUnits.AugmentedPresheaf

@[expose] public section

/-! # Restriction to the ordinary positive site represents the full mapping complex -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Concrete
variable {C : Cat} {W : Wide C} {X : SetPre (Augmented.cat W)} {A B : Part X}
    {P Q : Space W} {K L : Simp}

def NoExtra (A : Part X) := ∀ t : X.obj none, A.has t → False

abbrev actual (A : Part X) := Augmented.forget A.asPre.const

abbrev complex (A : Part X) (P : Space W) := Site.space A (Augmented.presheaf P)

def evaluate (p : Map K (complex A P)) : Mor ((actual A).tensor K) P where
  val x := {
    app := fun t => (p.app t.2).val (x := some x) t.1.val t.1.property
    natural := fun v t => congrArg (fun u => Site.Label.val u (x := some x) t.1.val t.1.property)
      (p.natural v t.2) }
  natural f k t := (p.app t.2).natural (Augmented.arr f k) t.1.val t.1.property

def abstractMap (h : NoExtra A) (q : Mor ((actual A).tensor K) P) :
    Map K (complex A P) where
  app s := {
    val := fun {x} => match x with
      | none => fun t k => (h t k).elim
      | some x => fun t k => (q.val x).app (⟨t,k⟩,s)
    natural := by
      rintro (_|x) (_|y) f t k
      · exact (h t k).elim
      · cases f
      · exact (h t k).elim
      exact q.natural f.val f.property (⟨t,k⟩,s) }
  natural := by
    intro m n u s
    apply Site.Label.ext
    rintro (_|x) t k
    · exact (h t k).elim
    exact (q.val x).natural u (⟨t,k⟩,s)

theorem beta (h : NoExtra A) (p : Map K (complex A P)) :
    abstractMap h (evaluate p) = p := by
  apply Map.ext
  intro m s
  apply Site.Label.ext
  rintro (_|x) t k
  · exact (h t k).elim
  rfl

theorem eta (h : NoExtra A) (q : Mor ((actual A).tensor K) P) :
    evaluate (abstractMap h q) = q := Mor.ext fun _ _ _ => rfl

end Concrete
end
end WeakUnits.Theta.Positive
