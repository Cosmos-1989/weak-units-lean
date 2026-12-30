module
public import Geometry.CliqueBound

@[expose] public section

/-! # Any obstruction to simultaneous typed substitution already occurs on one or two labels -/
namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
open Rewriting.NamedRegions
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}
    {A : Signature P.Edge} (p : C.Two x y)
    (F : Fill A P.sig) (S : A.Box → (drawing p.val).Event → Prop)
variable {I J : Set A.Box}

theorem restrict (h : F.Complete) (v : interprets p F S I) (e : J ⊆ I) :
    interprets p F S J := by
  obtain ⟨a,c⟩ := (flag_criterion p F S h I).mp v
  exact (flag_criterion p F S h J).mpr ⟨fun j w => a j (e w),fun _ m _ n d => c (e m) (e n) d⟩

theorem small_tests (h : F.Complete) :
    interprets p F S I ↔ (∀ i ∈ I, interprets p F S {i}) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → interprets p F S {i,j} := by
  constructor
  · intro t
    exact ⟨fun i m => restrict p F S h t (Set.singleton_subset_iff.mpr m),
      fun i m j n _ => restrict p F S h t (Set.insert_subset m
        (Set.singleton_subset_iff.mpr n))⟩
  · rintro ⟨u,v⟩
    apply (flag_criterion p F S h I).mpr
    refine ⟨fun i m => ((flag_criterion p F S h _).mp (u i m)).1 i rfl,?_⟩
    intro i m j n d
    exact ((flag_criterion p F S h _).mp (v i m j n d)).2
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) d

theorem witness (h : F.Complete) (v : ¬ interprets p F S I) :
    (∃ i ∈ I, ¬ interprets p F S {i}) ∨
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ¬ interprets p F S {i,j} := by
  rw [small_tests p F S h] at v
  grind

end
end WeakUnits.Geometry.Occurrence.Plane
