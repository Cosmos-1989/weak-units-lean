module
public import WeakUnits.CribleSpaces

@[expose] public section

/-! # Injective fibrancy restricts to a sieve of objects -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {U : Subsite W} {P Q : Space U.arrows} {T : Space W} {x y : C.Obj}

namespace Crible
open Vertical

variable (h : Crible U)

theorem range {a : Mor P Q} (e : U.mem x) (v : (Q.obj ⟨x,e⟩).obj n) :
    ((h.map a).val x).range.has (m := n) (Entry.mk e v) ↔ (a.val ⟨x,e⟩).range.has v := by
  constructor
  · rintro ⟨⟨_,t⟩,r⟩
    exact ⟨t,Entry.mk.inj r⟩
  rintro ⟨t,rfl⟩
  exact ⟨⟨e,t⟩,rfl⟩

theorem test {a : Mor P Q} (t : a.Local) : (h.map a).Local := by
  intro x K Z V k p
  have enter (e : U.mem x) {n} (v : (product (Q.obj ⟨x,e⟩).asSpace Z).obj n)
      (u : (box (a.val ⟨x,e⟩).range.asPart V).holds v) :
      (box ((h.map a).val x).range.asPart V).holds (Entry.mk e v.1,v.2) :=
    u.imp_left (h.range e v.1).mpr
  let old (e : U.mem x) : Partial (box (a.val ⟨x,e⟩).range.asPart V) K :=
    ⟨fun v j => p.val _ (enter e v j),fun b v j => p.nat b _ (enter e v j)⟩
  have g (e : U.mem x) := t ⟨x,e⟩ k (old e)
  refine ⟨fun v => (g v.1.inside).choose (v.1.val,v.2),?_,?_⟩
  · intro m n u v
    exact (g v.1.inside).choose_spec.1 u (v.1.val,v.2)
  rintro n ⟨⟨e,v⟩,s⟩ w
  exact (g e).choose_spec.2 (v,s) (w.imp_left (h.range e v).mp)

include h in
theorem fibrant (k : Fibrant T) : Fibrant (T.pull U.root) := by
  intro P Q a i t b
  obtain ⟨d,l⟩ := k (h.map a) (h.mono i) (h.test t) (h.toLarge b)
  refine ⟨⟨fun x => ⟨fun t => (d.val x.val).app (Entry.mk x.property t),
    fun u t => (d.val x.val).natural u (Entry.mk x.property t)⟩,?_⟩,?_⟩
  · intro x y n f v t
    exact d.natural f v (Entry.mk y.property t)
  exact Mor.ext fun x m t => congrArg (fun g : Mor (h.extend P) T =>
    (g.val x.val).app (m := m) (Entry.mk x.property t)) l
end Crible

end Augmented
end
end WeakUnits.Theta.Positive
