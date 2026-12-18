module
public import WeakUnits.MarkedNaturality
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # Strict adjoints to marked labels before fibrant replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

def Transform.plain (p : Transform X Y) : (X.maps Y).obj 0 where
  val x := ⟨fun t => (p.val x).app t.1,fun u t => (p.val x).natural u t.1⟩
  natural f t := p.natural f t.1

def Transform.forget (p : (X.maps Y).obj 0) : Transform X Y where
  val x := ⟨fun t => (p.val x).app (t,Arrow.drop _),
    fun u t => (p.val x).natural u (t,Arrow.drop _)⟩
  natural f t := p.natural f (t,Arrow.drop _)

theorem Transform.plain_forget (p : (X.maps Y).obj 0) : (forget p).plain = p :=
  Transform.ext fun x n t => congrArg (fun z => (p.val x).app (m := n) (t.1,z))
    (Arrow.ext fun i hi => (Nat.eq_zero_of_le_zero (t.2.bound i hi)).symm)

namespace Positive
variable {W : Wide C} {P : Space W} {B : Collapses C}
namespace Marking
variable (A : Marking B P) (F : Forms W) (p : Mor P (restrict W T))

theorem on_vertices : (A.valid T).has p.plain ↔
    ∀ i v, A.has i v → (T.act (B.arrow i)).saturation.has ((p.val _).app v) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  exact imp_congr_right fun _ => iff_of_eq
    (congrArg (T.act (B.arrow i)).saturation.has
      (congrArg (p.val _).app ((P.obj (B.upper i)).constant_zero v)))

theorem adjoint (t : Marks.Tests B T) :
    (∃ q : Transform (A.realization F) T, (A.label F).seq (arrow W q) = p) ↔
      (A.valid T).has p.plain := by
  rw [← A.essential F t p.plain]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.plain,rfl⟩
  rintro ⟨q,h⟩
  exact ⟨Transform.forget q,congrArg Mor.forget h⟩

theorem label_marked : (A.valid (A.realization F)).has (A.label F).plain :=
  ((A.select F _).app (Transform.id _).plain).property

end Marking
end Positive
end WeakUnits.Theta
