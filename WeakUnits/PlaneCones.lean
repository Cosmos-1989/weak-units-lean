module
public import WeakUnits.DiscretePlane
public import WeakUnits.ConicalBundle

@[expose] public section

/-! # Contractibility of the proper subdivisions of a nongenerating two-arrow -/
namespace WeakUnits.Rewriting
open Interval Stack Theta Collapse Join CutMaps
variable {P : Rules} {a : Cell P}

theorem Cell.horizontal_nonempty (h : a.count ≠ 0) : ¬ (free P).row.Idle a := by
  intro e
  apply h
  rw [show a = Cell.id [] from e]
  rfl

noncomputable def planeOrigin (h : a.count ≠ 0) : (planeAssembly a).slots.Origin :=
  (planeAssembly a).origin (Column.one (Cell.horizontal_nonempty h))
    (Column.initial (Cell.horizontal_nonempty h)) (0 : Fin 1)
    (fun i => Subsingleton.elim (α := Fin 1) i _)

theorem planeSlots (a : Cell P) (x : Column (free P).row a) : Listed (Fin x.n) :=
  ⟨_,List.mem_finRange⟩

theorem plane_finite (a : Cell P) : FiniteOrder (Over.all (free P).stack a) :=
  (planeGrothendieck a).finite ((planeAssembly a).finite (plane_base_finite a) (planeSlots a))

theorem discrete_base (h : a.count ≠ 0) (k : ∀ i, a ≠ Cell.box P i)
    (d : ∀ i j, ¬ (planeBook P).R a i j) : Contracts (Column.bases (free P).row a).rest := by
  obtain ⟨p,g,t⟩ := plane_widest a
  have u : ¬ (Column.bases (free P).row a).First p := by
    intro e
    have z := Cell.horizontal_nonempty h
    have w := Column.Refines.le (show p.Refines (Column.one z) from e _)
    have m : p.n = 1 := Nat.le_antisymm w (p.positive z)
    let i : Fin p.n := ⟨0,p.positive z⟩
    have v : (free P).row.Atom a := (p.only m i) ▸ g i
    obtain ⟨b,r⟩ := atom_discrete v h d
    exact k b r
  exact terminal ⟨p,u⟩ (fun q => t q.val)

theorem plane_cones (h : a.count ≠ 0) (k : ∀ i, a ≠ Cell.box P i) :
    Conical (Over.all (free P).stack a).rest ∧ Joins (Over.all (free P).stack a).rest := by
  have lift : Conical (planeAssembly a).Bundle.rest ∧ Joins (planeAssembly a).Bundle.rest := by
    by_cases c : ∃ i j, (planeBook P).R a i j
    · exact (planeAssembly a).comparable (planeOrigin h) (plane_base_finite a) (planeSlots a) c
    exact (planeOrigin h).joined ((planeBook P).listed a) (plane_base_finite a) (planeSlots a)
      (.inr (discrete_base h k (fun i j u => c ⟨i,j,u⟩)))
  exact ⟨(planeGrothendieck a).rest.conical lift.1,
    Joins.of_iso (planeGrothendieck a).rest lift.2⟩

theorem plane_atomic {b : P.Box} (p : Over (free P).stack (Cell.box P b)) :
    (Support.thetaSystem 2).globe p.shape := by
  have h := p.base.atom_size (planeWidth P) (box_atom P b)
  refine ⟨h,?_⟩
  intro i
  have m := Nat.le_antisymm h (p.base.positive (Cell.horizontal_nonempty Nat.one_ne_zero))
  have g := (p.columns i).size (planeLength P)
  change Shape.len _ ≤ (planeLength P).rank (p.base.path.edge i) at g
  rw [p.base.only m i] at g
  exact ⟨g,fun _ => trivial⟩

end WeakUnits.Rewriting
