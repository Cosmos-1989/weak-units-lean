module
public import WeakUnits.SpatialCones

@[expose] public section

/-! # The three-dimensional step of the nerve attachment theorem on Θ₃ -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Stack Strict3 Enriched Boundary CutMaps Cube
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem globe₃_eq {r t : C.Globe₃} (h : r.principal.val.count ≠ 0)
    (e : r.principal.val = t.principal.val) : r = t := by
  have n : r.principal.val.src.src ≠ [] := fun g => h (by rw [Cell3.blank g]; rfl)
  have v := t.principal.property
  rw [← e] at v
  exact Based.same (Sheet.globe_ext e) 0 (Nat.zero_le _) (r.principal.property.endpoints v n).1

theorem cube_only {Y : Roof} (p : C.Face₃ Y)
    (h : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := Y) p)
    {z : Z.shape.Box} (k : p.read = C.letter₃ z) : (Support.thetaSystem 3).globe Y := by
  have v := space_positive.mp ((Based.nondegenerate (thetaClosed 2) (p := p)).mp h)
  exact spatial_atomic (z := z)
    ⟨Y,p.sheet,((p.criterion _).mp k).2.trans (C.letter₃_val _),v⟩

noncomputable def ternaryWeights : Weights C.cubes.generated :=
  C.grade₃.generatorWeights C.cubes (fun s _ h i e =>
    C.cube_only s h (z := i) (e.trans (total_self (N := C.nerve₃) _)))

theorem spatial_proper (r : C.Globe₃) (h : ¬ C.cubes.generated.has (x := (topGlobe 3).obj) r) :
    Join.Conical (Fibre.proper C.nerve₃ r) ∧ Join.FiniteOrder (Fibre.proper C.nerve₃ r) := by
  have out : ¬ C.grade₃.lower.has (x := (topGlobe 3).obj) r := fun t => h (.inl t)
  have nd : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := (topGlobe 3).obj) r :=
    C.grade₃.reduced C.located₃ r out
  have c : r.principal.val.count ≠ 0 := out
  have k : ∀ i, r.principal.val ≠ Cell3.single (atom Z i) := by
    intro i e
    have v := C.globe₃_eq (r := r) (t := C.letter₃ i) c (e.trans (C.letter₃_val i).symm)
    exact h (.inr ⟨i,(theta 3).unit _,(C.nerve₃.ident (C.letter₃ i)).trans v.symm⟩)
  let F := SpatialFibre.forget r
  have b := spatial_finite r.principal.val
  let W := (Fibre.puncture nd (F.finite b)).trans F.rest
  exact ⟨W.conical (spatial_cones c k),W.finite (Thin.rest_finite b)⟩

theorem paste₃ {T : Pre (theta 3)} (fib : Descent.Injective T) (ret : LiftsRetracts T)
    (seg : (Support.thetaSystem 3).Segal T) : Exact T C.cubes.generated (full C.nerve₃) := by
  apply C.ternaryWeights.fibre_test (fun _ => SpatialFibre.rigid _) (fun _ h => C.preserve₃ h) _ fib ret seg
  intro r h
  have t := C.spatial_proper r h
  exact ⟨_,⟨OrderIso.refl _⟩,t.1,⟨t.2⟩⟩

end WeakUnits.Rewriting.Computad
