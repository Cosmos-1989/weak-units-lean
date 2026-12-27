module
public import WeakUnits.GlobeCriterion

@[expose] public section

/-! # Rectangular density from the defining homotopy limits of the generating globes -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

theorem transfer_unit {D : Cat} {V : Wide D} (F : Index V W)
    {Q : Space W} (a : Mor P Q) (k : ∀ x, KanObject (P.obj x))
    (l : ∀ x, KanObject (Q.obj x)) (w : a.Weak) (s : (Ran.unit F P).Weak) :
    (Ran.unit F Q).Weak := by
  have d : (Ran.map F (a.pull F)).Weak := Ran.map_weak _
    (fun t => k (F.obj t)) (fun t => l (F.obj t)) (fun t => w (F.obj t))
  intro x
  apply HEquiv.cancel_left (w x)
  change HEquiv ((a.seq (Ran.unit F Q)).val x)
  rw [← Ran.unit_natural]
  exact (s x).comp (d x)

variable {d : Nat}

theorem replace_iff {P : Space (site d)} (k : ∀ x, KanObject (P.obj x)) :
    Segal P ↔ Rect.SpinalOn d (Ran.ground (Ran.replace P)) := by
  have l : Fibrant (Ran.replace P) := Ran.replaced k
  rw [← criterion l]
  have e (x) := Faces.transport (R := levels d) (x := x) (Ran.eta P)
    k (Probes.object_kan l) (Ran.unit_id P)
  exact ⟨fun h x => (e x).mp (h x),fun h x => (e x).mpr (h x)⟩

theorem replace_pure_iff {Y : Space (PureSite.arrows d)} (k : ∀ x, KanObject (Y.obj x)) :
    PureSegal Y ↔ PureSite.Spinal (Ran.replace Y) := by
  have l : Fibrant (Ran.replace Y) := Ran.replaced k
  rw [← pure_criterion l]
  let I := (levels d).includeInert (PureSite.region d)
  let F := (levels d).incidenceOn (PureSite.region d) (Rect.pure_globe d)
  let a := (Ran.eta Y).pull I
  have t : a.Weak := fun x => Ran.unit_id Y (I.obj x)
  exact ⟨transfer_unit F a (fun x => k (I.obj x)) (fun x => Probes.object_kan l (I.obj x)) t,
    Ran.unit_weak (F := F) a (fun x => k (I.obj x)) (fun x => Probes.object_kan l (I.obj x)) t⟩

theorem density {P : Space (site d)} (k : ∀ x, KanObject (P.obj x)) (s : Segal P) :
    (Ran.unit (Rect.rho d) P).Weak :=
  Ran.unit_weak (Ran.eta P) k (Probes.object_kan (Ran.replaced k)) (Ran.unit_id P)
    (Ran.density_positive d ((replace_iff k).mp s))

theorem pure_density {Y : Space (PureSite.arrows d)} (k : ∀ x, KanObject (Y.obj x))
    (s : PureSegal Y) : (Ran.unit (PureSite.rectangles d) Y).Weak :=
  Ran.unit_weak (Ran.eta Y) k (Probes.object_kan (Ran.replaced k)) (Ran.unit_id Y)
    (PureSite.density ((replace_pure_iff k).mp s))

/-- Lemma 7.2. Both Segal hypotheses refer to cones indexed by generating
globes and their inert factorizations. No lifting hypothesis on a Segal
map or an endpoint map occurs here. -/
theorem lemma_7_2 (d : Nat) :
    (∀ P : Space (site d), (∀ x, KanObject (P.obj x)) → Segal P →
      (Ran.derivedUnit (Rect.rho d) P).Weak) ∧
    (∀ Y : Space (PureSite.arrows d), (∀ x, KanObject (Y.obj x)) → PureSegal Y →
      (Ran.derivedUnit (PureSite.rectangles d) Y).Weak) :=
  ⟨fun _ k s => (Ran.derivedUnit_iff (fun _ => k _)).mpr (density k s),
    fun _ k s => (Ran.derivedUnit_iff (fun _ => k _)).mpr (pure_density k s)⟩

end Globes
end
end WeakUnits.Theta.Positive
