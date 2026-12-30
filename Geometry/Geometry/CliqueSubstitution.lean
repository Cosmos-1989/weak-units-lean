module
public import Geometry.OccurrenceCliques

@[expose] public section

/-! # One simultaneous typed substitution for every clique of full occurrences -/
namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
open Rewriting.NamedRegions
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}
    {A : Signature P.Edge} (p : C.Two x y)
    (F : Fill A P.sig) (S : A.Box → (drawing p.val).Event → Prop)
def interprets (I : Set A.Box) :=
  let u := fun a : I => a.val
  ∃ s : Based C.graph x y (NamedRegions.select A u),
    Realizes (supports S u) (pick F u) s.raw ∧ Based.fill C s (pick F u) = p ∧
    (∀ H : Fill (NamedRegions.select A u) P.sig, C.input (Based.fill C s H) = C.input p ∧
      C.output (Based.fill C s H) = C.output p) ∧
    ∀ t : Based C.graph x y (NamedRegions.select A u),
      Realizes (supports S u) (pick F u) t.raw → t = s

theorem interpretation (I : Set A.Box) :
    interprets p F S I ↔
      Solves C.graph x y (supports S (fun a : I => a.val)) (pick F (fun a : I => a.val)) := by
  constructor
  · rintro ⟨s,w,_,_,e⟩
    exact ⟨s,w,e⟩
  rintro ⟨s,w,e⟩
  exact ⟨s,w,actual_fill (C := C) (s := s) (drawn p.val) w,
    replacements (C := C) (s := s) (drawn p.val) w,e⟩

theorem flag_criterion (h : F.Complete) (I : Set A.Box) :
    interprets p F S I ↔ (∀ a ∈ I, valid p F S a) ∧ (graph p F S).IsClique I := by
  rw [interpretation,typed_principal C.low (drawn_walk p) (F := F) (S := S) h,
    clique_iff p F S h I]
  exact and_congr_left' ⟨fun l a e => l ⟨a,e⟩,fun l a => l a a.property⟩

theorem lemma_2_3 (h : F.Complete) (o : ∀ a, valid p F S a) (I : Set A.Box) :
    (graph p F S).IsClique I ↔ interprets p F S I :=
  ⟨fun d => (flag_criterion p F S h I).mpr ⟨fun a _ => o a,d⟩,
    fun v => ((flag_criterion p F S h I).mp v).2⟩

end
end WeakUnits.Geometry.Occurrence.Plane
