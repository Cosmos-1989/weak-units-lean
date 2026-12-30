module
public import WeakUnits.ProductNamesOrder

@[expose] public section

/-! # Disjoint order and functorial renaming for both lower products -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- Names occur exactly once in each input. Empty scripts represent
identity factors. Every further change of names acts by the disjoint
sum of the two changes, including when the histories also change. -/
theorem products [DecidableEq I] [DecidableEq J] {z : Cell P}
    (e : Composes d x y z) (r : Executes x p x') (t : Executes y q y')
    (m : Enumerates (labels p)) (n : Enumerates (labels q)) :
    ∃ s, Packed d y x' p q s ∧ (∀ u, Packed d y x' p q u → u = s) ∧
      (∃ z', Composes d x' y' z' ∧ Executes z s z') ∧ Enumerates (labels s) ∧
      Earlier s = sumOrder (Earlier p) (Earlier q) ∧
      ∀ {K L : Type} (f : I → K) (g : J → L) (v : Script Z K) (u : Script Z L) a,
        Executes x v x' → Executes y u y' → Packed d y x' v u a →
        Renames f p v → Renames g q u → Renames (Sum.map f g) s a := by
  obtain ⟨h,rfl⟩ := composes_iff.mp e
  have l := executes_iff.mp r
  have k := executes_iff.mp t
  refine ⟨d.packed y x' p q,(packed_iff h l k).mpr rfl,fun _ => (packed_iff h l k).mp,
    ⟨d.prod x' y',composes_iff.mpr ⟨h.replace l.parallel k.parallel,rfl⟩,?_⟩,?_,?_,?_⟩
  · apply executes_iff.mpr
    rw [Axis.plain_packed]
    exact h.run l k
  · rw [Axis.labels_packed]
    exact m.sum n
  · rw [earlier_eq,earlier_eq,earlier_eq]
    exact product_order h l k m n
  intro K L f g v u a o b c i j
  rw [(packed_iff h (executes_iff.mp o) (executes_iff.mp b)).mp c]
  exact renames_packed h l k i j

end WeakUnits.Rewriting.Syntax
