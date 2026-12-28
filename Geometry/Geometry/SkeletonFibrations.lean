module
public import Geometry.LabelComparison
public import WeakUnits.AssignedFibrancy

@[expose] public section

/-! # Injective fibrations on the Mathlib cospan and its pullback -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

def tests (C : Theta.Cat) : MorphismProperty (Full C) :=
  fun _ _ f => Mono f ∧ pointwise C f

theorem explicit_fibration (b : Basis d H) (k : InjectiveFibrant X) :
    (tests C).rlp (transform (d.unit X)) := by
  intro A B u m
  constructor
  intro f g s
  have e := congrArg readMap s.w
  rw [read_comp,read_comp] at e
  obtain ⟨p,l,r⟩ := b.unit_lifts k (readMap u) ((mono_iff _).mp m.1)
    ((pointwise_iff _).mp m.2) (readMap f) (readMap g) e
  refine ⟨⟨fromDiagram B X p,read_injective ?_,read_injective ?_⟩⟩
  · exact l
  exact r

theorem unit_fibration (b : Basis d H) (F : Full C) (k : Fibrant F) :
    (tests C).rlp (unit H.i F) := by
  obtain ⟨X,rfl⟩ := ranges F
  rw [← unit_comparison b X]
  exact (tests C).rlp.comp_mem _ _ (explicit_fibration b ((fibrant_iff _).mp k))
    ((tests C).rlp_of_isIso (comparison b X).hom)

theorem boundary_fibration (b : Basis d H) (P : Label H.i) (k : Fibrant P.right) :
    (tests C).rlp P.boundary :=
  MorphismProperty.of_isPullback P.square (unit_fibration b _ k)

theorem total_fibrant {F G : Full C} {p : F ⟶ G} (v : (tests C).rlp p)
    (k : Fibrant G) : Fibrant F := by
  intro A B i m w f
  obtain ⟨g,e⟩ := k i m w (f ≫ p)
  have l := v i ⟨m,w⟩
  have sq : CommSq f i p g := ⟨e.symm⟩
  exact ⟨sq.lift,sq.fac_left⟩

theorem ran_fibrant (i : Theta.Fun D C) {A : Full D} (k : Fibrant A) :
    Fibrant ((ran i).obj A) := by
  intro F G u m w f
  have l : Mono ((res i).whiskerLeft u) :=
    (mono_iff _).mpr (fun x => (mono_iff _).mp m (i.obj x))
  obtain ⟨g,e⟩ := k _ l (fun x => w ((res i).obj x))
    ((res i).whiskerLeft f ≫ counit i A)
  refine ⟨Functor.liftOfIsRightKanExtension _ (counit i A) G g,?_⟩
  apply Functor.hom_ext_of_isRightKanExtension _ (counit i A)
  rw [Functor.whiskerLeft_comp,Category.assoc,Functor.liftOfIsRightKanExtension_fac,e]

theorem apex_fibrant (b : Basis d H) (P : Label H.i) (u : Fibrant P.left)
    (k : Fibrant P.right) : Fibrant P.apex :=
  total_fibrant (boundary_fibration b P k) (ran_fibrant _ u)

end
end WeakUnits.Geometry.Sites.Skeleton
