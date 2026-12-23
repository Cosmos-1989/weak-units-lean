module
public import WeakUnits.NerveObstruction

@[expose] public section

/-! # The three low-dimensional obstruction tests and the substitution argument -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

variable (A : Base P Z) (d : ∀ j, Acyclic (P.obj j)) (k : KanObject Z)
    (l : ∀ j, KanFibration (A.proj j))

include d k l

/-- Degree one, or a contractible subdivision nerve in any degree. -/
theorem contractible_index (h : Contracts J) : Acyclic A.limit.space :=
  A.acyclic_if_uniform d k l (contractions h Z)

/-- Degree three. Every prescribed boundary extends, with contractible choice. -/
theorem zero_type (h : Obstruction.Connected J.Hom a) (z : Truncated Z) :
    Acyclic A.limit.space :=
  A.acyclic_if_uniform d k l (uniform_truncated h z)

/-- Degree two. A single solution suffices for all relative parameter problems. -/
theorem one_type (h : Obstruction.Connected J.Hom a) (z : OneType Z)
    (r : Nonempty (A.limit.space.obj 0)) : Acyclic A.limit.space := by
  obtain ⟨s⟩ := r
  intro L W
  exact A.acyclic_at d k l s (fun y => uniform_truncated h (z s.value y)) W

theorem criterion (h : Obstruction.Connected J.Hom a) (z : OneType Z) (s : P.limit.obj 0) :
    Acyclic A.limit.space ↔ Null (A.projMap.onLimit.app s) :=
  ⟨fun r => (A.obstruction_iff d l s).mp (Acyclic.point r),
    fun v => A.one_type d k l h z ((A.obstruction_iff d l s).mpr v)⟩

/-- Substitution can annihilate the obstruction without a solution on the enlarged term. -/
theorem substitution {I : Category.{0,0}} (f : Fun I J) {b : J.Obj}
    (w : Homotopic (induced f) (induced (fix I b))) {i : I.Obj}
    (h : Obstruction.Connected I.Hom i) (z : OneType Z) :
    Acyclic (A.reindex f).limit.space := by
  obtain ⟨s⟩ := Acyclic.point (limit_acyclic d)
  intro L W
  exact ((A.reindex f).criterion (fun j => d (f.obj j)) k (fun j => l (f.obj j))
    h z ((P.restrict f).app s)).mpr (A.reindex_null f w s) W
end Diagram.Base
end WeakUnits.Bar
