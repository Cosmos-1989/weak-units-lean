module
public import Geometry.StrictSlotEvents
public import Geometry.StrictChartProjection
public import Geometry.LowerSetJoin

@[expose] public section

/-! # Subdivisions indexed by the least dimension of the principal arrow

The source of a chart is a strict functor into the final three-category.
Recovering the lower cell from its principal arrow should not require a
choice of a decomposition or a history.  We identify the two relevant
strata and use their inverses to index both subdivision comparisons.
-/
namespace WeakUnits.Geometry.Subdivision.StrictComputad.Principal
open CategoryTheory StrictTower
open StrictTower.Globes (cells globular)
open StrictTower.Globes.Internal (Old Computad)
noncomputable section

variable (P : Computad)
abbrev Layer (j : ℕ) := {r : P.Arrow // (description 3).HasDimension r j}
abbrev Planar := {x : (cells 3 2).obj P.H // ¬ Old 2 P.m x}
abbrev Spatial := {x : (cells 3 3).obj P.T // ¬ Old 3 P.k x}

theorem plane_injective : Function.Injective P.planeArrow := by
  intro x y e
  have h := P.partitions.inj₂ ((P.enter_plane x).symm.trans
    ((congrArg P.enter e).trans (P.enter_plane y)))
  exact ((globular 3 2).read_name x).symm.trans
    ((congrArg (globular 3 2).read h).trans ((globular 3 2).read_name y))

theorem volume_injective : Function.Injective P.volume := by
  intro x y e
  have h := (P.volume_name x).symm.trans (e.trans (P.volume_name y))
  exact ((globular 3 3).read_name x).symm.trans
    ((congrArg (globular 3 3).read h).trans ((globular 3 3).read_name y))

theorem unique_degree {r : P.Arrow} {i j : ℕ}
    (h : (description 3).HasDimension r i) (k : (description 3).HasDimension r j) :
    i = j := ((P.dimension r i).mp h).symm.trans ((P.dimension r j).mp k)

/-- A genuine plane in the second skeleton is determined by its image
even when this image is presented by an iterated identity. -/
def planes : Planar P ≃ Layer P 2 :=
  Equiv.ofBijective (fun x => ⟨P.planeArrow x.val,P.plane_dimension x.val x.property⟩) (by
    refine ⟨fun _ _ e => Subtype.ext (plane_injective P (congrArg Subtype.val e)),?_⟩
    rintro ⟨r,h⟩
    rcases P.stratification r with v | ⟨a,t,rfl⟩ | ⟨a,t,rfl⟩ | ⟨a,t,rfl⟩
    · cases unique_degree P h ((P.zero r).mpr v)
    · cases unique_degree P h (P.path_dimension a t)
    · exact ⟨⟨a,t⟩,rfl⟩
    · cases unique_degree P h (P.volume_dimension a t))

def volumes : Spatial P ≃ Layer P 3 :=
  Equiv.ofBijective (fun x => ⟨P.volume x.val,P.volume_dimension x.val x.property⟩) (by
    refine ⟨fun _ _ e => Subtype.ext (volume_injective P (congrArg Subtype.val e)),?_⟩
    rintro ⟨r,h⟩
    rcases P.stratification r with v | ⟨a,t,rfl⟩ | ⟨a,t,rfl⟩ | ⟨a,t,rfl⟩
    · cases unique_degree P h ((P.zero r).mpr v)
    · cases unique_degree P h (P.path_dimension a t)
    · cases unique_degree P h (P.plane_dimension a t)
    · exact ⟨⟨a,t⟩,rfl⟩)

variable (r : P.Arrow)

def base₂ : ObjectProperty (All P r) := fun p => Computad.PlaneBase p.shape
def base₃ : ObjectProperty (All P r) := fun p => Computad.VolumeBase p.shape

def puncture (B : ObjectProperty (All P r)) : ObjectProperty (All P r) :=
  fun p => B p ∧ ¬ (Theta.Support.thetaSystem 3).globe p.shape

/-- The projection of the Grothendieck construction collapses the top
strings.  The second comparison uses the same base with its globe removed. -/
def Subdivisions (B : ObjectProperty (All P r)) (D : B.FullSubcategory ⥤ Cat.{0,0})
    (J : Type) [SmallCategory J] : Prop :=
  (∃ e : IsoCat (All P r) (Grothendieck D),
    let π := e.functor ⋙ Grothendieck.forget D
    B.ι ⋙ π = 𝟭 _ ∧ Nonempty (B.ι ⊣ π)) ∧
  ∃ f : Proper P r ⥤ CategoryTheory.Join J (puncture P r B).FullSubcategory,
    RealizesEquivalence f

/-- Only the principal arrow changes when transporting the slot diagram. -/
def planeDiagram (a : Planar P) (e : P.planeArrow a.val = r) :
    (base₂ P r).FullSubcategory ⥤ Cat.{0,0} := by
  subst r
  exact SlotCuts.Plane.eventDiagram P a.val

def volumeDiagram (a : Spatial P) (e : P.volume a.val = r) :
    (base₃ P r).FullSubcategory ⥤ Cat.{0,0} := by
  subst r
  exact SlotCuts.Space.eventDiagram P a.val

theorem plane_subdivisions (h : (description 3).HasDimension r 2) :
    let a := (planes P).symm ⟨r,h⟩
    Subdivisions P r (base₂ P r)
      (planeDiagram P r a (congrArg Subtype.val ((planes P).apply_symm_apply ⟨r,h⟩)))
      (CutOrder.BoxCuts P a.val) := by
  let a := (planes P).symm ⟨r,h⟩
  suffices ∀ x : Planar P, ∀ e : P.planeArrow x.val = r,
      Subdivisions P r (base₂ P r) (planeDiagram P r x e) (CutOrder.BoxCuts P x.val) from
    this a _
  rintro x rfl
  refine ⟨⟨SlotCuts.Plane.by_events P x.val,?_⟩,
    CutOrder.planar P x.val x.property,CutOrder.planar_join P x.val x.property⟩
  dsimp only
  erw [SlotCuts.Plane.by_events_projection]
  exact ⟨PlaneCuts.retract P x.val,⟨PlaneCuts.collapseAdjunction P x.val⟩⟩

theorem volume_subdivisions (h : (description 3).HasDimension r 3) :
    let a := (volumes P).symm ⟨r,h⟩
    Subdivisions P r (base₃ P r)
      (volumeDiagram P r a (congrArg Subtype.val ((volumes P).apply_symm_apply ⟨r,h⟩)))
      (CutOrder.EventCuts P a.val) := by
  let a := (volumes P).symm ⟨r,h⟩
  suffices ∀ x : Spatial P, ∀ e : P.volume x.val = r,
      Subdivisions P r (base₃ P r) (volumeDiagram P r x e) (CutOrder.EventCuts P x.val) from
    this a _
  rintro x rfl
  refine ⟨⟨SlotCuts.Space.by_events P x.val,?_⟩,
    CutOrder.spatial P x.val x.property,CutOrder.spatial_join P x.val x.property⟩
  dsimp only
  erw [SlotCuts.Space.by_events_projection]
  exact ⟨VolumeCuts.retract P x.val,⟨VolumeCuts.collapseAdjunction P x.val⟩⟩

end
end WeakUnits.Geometry.Subdivision.StrictComputad.Principal
