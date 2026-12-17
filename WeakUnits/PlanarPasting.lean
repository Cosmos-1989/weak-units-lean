module
public import WeakUnits.PlaneCones

@[expose] public section

/-! # The two-dimensional step of the nerve attachment theorem on Θ₂ -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Stack Enriched Boundary Join CutMaps
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem globe₂_eq {r t : C.Globe₂} (h : r.principal.val.count ≠ 0)
    (e : r.principal.val = t.principal.val) : r = t := by
  have n : r.principal.val.src ≠ [] := fun g => h (by rw [Cell.blank g]; rfl)
  have v := t.principal.property
  rw [← e] at v
  exact Based.same (Label.globe_ext e) 0 (Nat.zero_le _) (r.principal.property.endpoints v n).1

theorem box_only {X : Stack.Board} (p : C.Face₂ X)
    (h : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := X) p)
    {i : P.Box} (k : p.read = C.letter₂ i) : (Support.thetaSystem 2).globe X := by
  have v := (Label.reduced (planeLength P).directed (p := p.panel)).mp
    ((Based.nondegenerate (thetaClosed 1) (p := p)).mp h)
  exact plane_atomic (b := i)
    ⟨X,p.panel,((p.criterion _).mp k).2.trans (C.letter₂_val _),v.1,v.2⟩

noncomputable def binaryWeights : Weights C.boxes.generated :=
  C.grade₂.generatorWeights C.boxes (fun s _ h i e =>
    C.box_only s h (i := i) (e.trans (total_self (N := C.nerve₂) _)))

theorem plane_proper (r : C.Globe₂)
    (h : ¬ C.boxes.generated.has (x := (topGlobe 2).obj) r) :
    Conical (Fibre.proper C.nerve₂ r) ∧ FiniteOrder (Fibre.proper C.nerve₂ r) := by
  have out : ¬ C.grade₂.lower.has (x := (topGlobe 2).obj) r := fun t => h (.inl t)
  have nd : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := (topGlobe 2).obj) r := C.grade₂.reduced C.located₂ r out
  have c : r.principal.val.count ≠ 0 := out
  have k : ∀ i, r.principal.val ≠ Cell.box P i := by
    intro i e
    have v := C.globe₂_eq (r := r) (t := C.letter₂ i) c (e.trans (C.letter₂_val i).symm)
    exact h (.inr ⟨i,(theta 2).unit _,(C.nerve₂.ident (C.letter₂ i)).trans v.symm⟩)
  let F := PlanarFibre.forget r
  have b := plane_finite r.principal.val
  let W := (Fibre.puncture nd (F.finite b)).trans F.rest
  exact ⟨W.conical (plane_cones c k).1,W.finite (Thin.rest_finite b)⟩

theorem paste₂ {T : Pre (theta 2)} (fib : Descent.Injective T) (ret : LiftsRetracts T)
    (seg : (Support.thetaSystem 2).Segal T) : Exact T C.boxes.generated (full C.nerve₂) := by
  apply C.binaryWeights.fibre_test (fun _ => PlanarFibre.rigid _) (fun _ h => C.preserve₂ h) _ fib ret seg
  intro r h
  have t := C.plane_proper r h
  exact ⟨_,⟨OrderIso.refl _⟩,t.1,⟨t.2⟩⟩

end WeakUnits.Rewriting.Computad
