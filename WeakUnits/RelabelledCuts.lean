module
public import WeakUnits.EventTransport
public import WeakUnits.FactorChains

@[expose] public section

/-! # Pulling a flag of cuts back along a change of occurrence names -/
namespace WeakUnits.Cutting
open Words Orders Factorizations
variable {G C E I J : Type} {M : Model G C} {a : C}
  {D : Events M a E} {F : Events M a I} {H : Events M a J}
  {s : List E} {l : List G} {f : E → I}
variable [DecidableEq E] [DecidableEq I]

theorem Relabels.prefix_set (r : Relabels D F f) (h : D.run s l) (n : Nat) :
    initial (s.map f) n ∘ f = initial s n := by
  funext i
  have b := List.idxOf_lt_length_iff.mpr (D.full h i)
  have k : s.idxOf i < (s.map f).length := by simpa
  have e := (F.distinct (r h)).idxOf_getElem _ k
  rw [List.getElem_map,List.getElem_idxOf] at e
  simp only [Function.comp_apply,initial,e]

theorem Relabels.ideals (r : Relabels D F f) (h : D.run s l) (K : List Nat) :
    (Factorizations.ideals (s.map f) K).map (fun t => t ∘ f) = Factorizations.ideals s K := by
  rw [Factorizations.ideals,Factorizations.ideals,List.map_map]
  exact List.map_congr_left (fun i _ => r.prefix_set h i)

theorem Relabels.flag (r : Relabels D F f) {p : List C} {U : List (I → Bool)}
    (v : F.Matches p U) : D.Matches p (U.map (fun t => t ∘ f)) := by
  obtain ⟨z,k,K,h,b,rfl⟩ := v
  obtain ⟨s,u⟩ := D.valid.mp (F.valid.mpr ⟨_,h⟩)
  rw [← F.named (r u) h]
  exact ⟨s,k,K,u,b,(r.ideals u K).symm⟩

end WeakUnits.Cutting
