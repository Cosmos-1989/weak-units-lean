module
public import WeakUnits.FillerFibrations
public import WeakUnits.EdgeBorder

@[expose] public section

/-! # Contractions relative to a prescribed section of a trivial fibration -/

namespace WeakUnits.Pasting
open Cylinder (const)
open Fillers (inc)
variable {X Y : Simp} {p : Map X Y}

namespace Fillers
variable {K : Simp} {U : Sub K} {l : PartialMap U X} {r : PartialMap (full K) Y}

theorem edge (a : Acyclic X) (s t : X.obj 0) :
    ∃ e : X.obj 1, Arc.atEnd e 0 = s ∧ Arc.atEnd e 1 = t := by
  obtain ⟨e,b,_⟩ := Arc.lift_ends a.trivial (Fin.cases s (fun _ => t)) () (fun _ => rfl)
  exact ⟨e,b 0,b 1⟩

theorem evaluation {f : (space p l r).obj 1} {g : (space p l r).obj 0} {i : Fin 2}
    (e : Arc.atEnd f i = g) {m : Nat} (x : K.obj m) :
    f.val.app (x,const i m) = g.val.app (x,Arrow.drop m) :=
  congrArg (fun t : (space p l r).obj 0 => t.val.app (m := m) (x, Arrow.drop m)) e

end Fillers

/-- Keep the given section fixed on the whole interval. The two ends
are lifts in the same relative mapping space over the base. -/
theorem TrivialFibration.with_section (h : TrivialFibration p) (s : Map Y X)
    (r : ∀ {m} (y : Y.obj m), p.app (s.app y) = y) :
    ∃ c : Contraction p, c.sectionMap = s := by
  let l := (identity X).partial.restr (inc s.range)
  let F := Fillers.space p l p.partial
  have k : Fillers.Acyclic F := Fillers.of_trivial_fibration
    (PartialMap.ext fun _ _ => rfl) h
  let a : F.obj 0 :=
    ⟨⟨fun t => s.app (p.app t.1),fun f t =>
      (congrArg s.app (p.natural f t.1)).trans (s.natural f _)⟩,by
      intro m x v
      refine ⟨?_,r _⟩
      rintro ⟨y,rfl⟩
      exact congrArg s.app (r y)⟩
  let b : F.obj 0 := ⟨⟨fun t => t.1,fun _ _ => rfl⟩,fun _ _ => ⟨fun _ => rfl,rfl⟩⟩
  obtain ⟨e,i,j⟩ := Fillers.edge k a b
  exact ⟨⟨s,r,fun x t => e.val.app (x,t),fun u x t => e.val.natural u (x,t),
    Fillers.evaluation i,Fillers.evaluation j,fun x t => (e.property x t).2,
    fun y t => (e.property _ t).1 ⟨y,rfl⟩⟩,rfl⟩

end WeakUnits.Pasting
