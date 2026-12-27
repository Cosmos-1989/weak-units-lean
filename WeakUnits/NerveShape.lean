module
public import WeakUnits.ThinKanNerves
public import WeakUnits.AcyclicFibres

@[expose] public section

/-! # Contractibility of a preorder nerve in a Kan model -/
namespace WeakUnits.Pasting.Shape
open Fillers
variable {X : Simp}

theorem contractible_iff (X : Simp) : Acyclic (obj X) ↔ KanTest (terminate X) := by
  have k : KanObject (discrete Unit) := discrete_kan Unit
  constructor
  · intro a
    exact KanTest.comp (tested X) (KanTest.of_equiv (HEquiv.of_trivial a.trivial))
  intro t
  have e : HEquiv (terminate (obj X)) :=
    KanTest.detect (KanTest.cancel_left (tested X) t) (kan X) k
  obtain ⟨s,l,r⟩ := e
  have a : Acyclic (discrete Unit) :=
    fun {_} _ _ => ⟨terminate _,fun _ _ => rfl⟩
  intro L
  exact Acyclic.transfer (p := s) a (kan X) ⟨_,r,l⟩

end WeakUnits.Pasting.Shape

namespace WeakUnits.Join.Nerves
open CutMaps CutMaps.Nerve
open Pasting (Simp HEquiv KanTest)
open Pasting.Fillers (terminate Acyclic)
variable {I J : Thin}

noncomputable def typeOf (I : Thin) := Pasting.Shape.obj (simp I)

noncomputable def induced (f : Map I J) : Pasting.Map (typeOf I) (typeOf J) :=
  Pasting.Shape.map (map f)

theorem kan (I : Thin) : Pasting.KanObject (typeOf I) := Pasting.Shape.kan _

theorem terminal (h : Contracts I) : HEquiv (terminate (simp I)) := by
  obtain ⟨x,e⟩ := h
  let s : Pasting.Map (Pasting.discrete Unit) (simp I) :=
    ⟨fun _ => constant _ x,fun _ _ => rfl⟩
  exact ⟨s,(zig e).symm,.refl _⟩

theorem direct (h : Contracts I) : Acyclic (typeOf I) :=
  (Pasting.Shape.contractible_iff _).mpr (KanTest.of_equiv (terminal h))

theorem conical (h : Conical I) : Acyclic (typeOf I) := by
  have b : KanTest (map (base I)) := by
    apply KanTest.of_extension
    · intro n s t e
      exact map_eq fun i => Option.some.inj
        (congrArg (fun r : Simplex (cone I) n => r.app i) e)
    apply Vertical.Anodyne.change (anodyne (I := cone I) (P := rim I)
      (fun k a => h k a))
    intro n s
    constructor
    · exact fun p => ⟨origin s p,origin_eq s p⟩
    rintro ⟨t,rfl⟩
    exact fun _ => True.intro
  have c : Contracts (cone I) := ⟨none,.up fun x => by cases x <;> exact True.intro⟩
  intro L
  exact (Pasting.Shape.contractible_iff _).mpr
    (KanTest.comp b (KanTest.of_equiv (terminal c)))

end WeakUnits.Join.Nerves
