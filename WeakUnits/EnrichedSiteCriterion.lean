module
public import WeakUnits.MixedGenerators
public import WeakUnits.ReflectedMappingTests

@[expose] public section

/-! # Comparison of the local mapping tests by the enriched diagonal adjunction -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Theory (Pointwise Local)
variable {I : Index V W} {M : Pre C → Prop} {N : Pre D → Prop}
  {X Y : Pre C} {U Z : Pre D}

/-- The three object-level assertions needed at a change of site. -/
structure Comparison (I : Index V W) (M : Pre C → Prop) (N : Pre D → Prop) : Prop where
  right : ∀ {T}, N T → M (I.rightObj T)
  evaluate : ∀ {T}, N T → Pointwise (I.eval T)
  represent : ∀ {T}, M T → ∃ R, N R ∧ ∃ u : Transform T (I.rightObj R), Pointwise u

theorem mapping (I : Index V W) (p : Transform X Y) (U : Pre D) :
    HEquiv ((p.pull I.toFun).into U) ↔ HEquiv (p.into (I.rightObj U)) := by
  let a := I.mappingIso X U
  let b := I.mappingIso Y U
  have e : (p.into (I.rightObj U)).thenMap a.to =
      b.to.thenMap ((p.pull I.toFun).into U) := rfl
  exact ⟨fun h => HEquiv.cancel_right (.of_iso a)
    ((congrArg HEquiv e).mpr ((HEquiv.of_iso b).comp h)),
    fun h => HEquiv.cancel_left (.of_iso b) ((congrArg HEquiv e).mp (h.comp (.of_iso a)))⟩

theorem Comparison.local_iff (d : Comparison I M N) (L : Theory M) (p : Transform X Y) :
    Local M p ↔ Local N (p.pull I.toFun) := by
  refine ⟨fun h T k => (mapping _ _ _).mpr (h _ (d.right k)),fun h T k => ?_⟩
  obtain ⟨R,s,u,e⟩ := d.represent k
  have w := Rezk.Kan.Enriched.Reflection.out_equiv e (L.fibrant k) (L.fibrant (d.right s))
  have v : (p.into T).thenMap (u.out X) = (u.out Y).thenMap (p.into (I.rightObj R)) := rfl
  exact HEquiv.cancel_right (w X) ((congrArg HEquiv v).mpr
    ((w Y).comp ((mapping _ _ _).mp (h R s))))

theorem Comparison.transpose (d : Comparison I M N) (L : Theory M) (R : Theory N)
    (k : N U) (f : Transform X (I.rightObj U)) :
    Local M f ↔ Local N ((f.pull I.toFun).thenMap (I.eval U)) := by
  rw [d.local_iff L f]
  have w := R.of_pointwise (d.evaluate k)
  exact ⟨fun h T t => (w T t).comp (h T t),
    fun h T t => HEquiv.cancel_left (w T t) (h T t)⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
