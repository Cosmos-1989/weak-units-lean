module
public import Geometry.GlobeUnitFibre

@[expose] public section

/-! # The actual vertex subcomplex as a pullback and its base change isomorphism -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace Vertex
variable {X Y A B : SSet.{0}} {f : X ⟶ Y} {a : X ⟶ A} {b : Y ⟶ B} {g : A ⟶ B}

abbrev fibre (a : X ⟶ A) (p : A _⦋0⦌) := (SSet.Subcomplex.ofSimplex p).preimage a
abbrev point (p : A _⦋0⦌) : ⊤_ SSet.{0} ⟶ A := SSet.const p

theorem over (a : X ⟶ A) (p : A _⦋0⦌) (u : K ⟶ X) (t : K ⟶ ⊤_ SSet.{0}) :
    u ≫ a = t ≫ point p ↔ SSet.Subcomplex.range u ≤ fibre a p := by
  constructor
  · rintro h j _ ⟨x,rfl⟩
    exact (GlobeBoundary.mem_vertex _ _ _ _).mpr
      (ConcreteCategory.congr_hom (NatTrans.congr_app h j) x)
  intro h
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  exact (GlobeBoundary.mem_vertex _ _ _ _).mp (h j ⟨x,rfl⟩)

theorem square (a : X ⟶ A) (p : A _⦋0⦌) :
    IsPullback (fibre a p).ι (Limits.terminal.from _) a (point p) := by
  have c : (fibre a p).ι ≫ a = Limits.terminal.from _ ≫ point p := by
    apply (over _ _ _ _).mpr
    rintro j _ ⟨x,rfl⟩
    exact x.property
  have w (s : PullbackCone a (point p)) := (over a p s.fst s.snd).mp s.condition
  refine ⟨⟨c⟩,⟨PullbackCone.IsLimit.mk c (fun s => SSet.Subcomplex.lift s.fst (w s))
    (fun s => SSet.Subcomplex.lift_ι s.fst (w s)) (fun _ => Limits.terminal.hom_ext _ _) ?_⟩⟩
  intro s l h _
  exact (cancel_mono (fibre a p).ι).mp (h.trans (SSet.Subcomplex.lift_ι _ (w s)).symm)

theorem pasted (w : IsPullback f a b g) (p : A _⦋0⦌) :
    IsPullback ((fibre a p).ι ≫ f) (Limits.terminal.from _) b (point (g.app _ p)) := by
  have m := (square a p).paste_horiz w
  rw [point,SSet.const_comp] at m
  exact m

def baseChange (w : IsPullback f a b g) (p : A _⦋0⦌) :
    (fibre a p : SSet) ≅ (fibre b (g.app _ p) : SSet) :=
  (pasted w p).isoIsPullback _ _ (square b _)

theorem baseChange_hom (w : IsPullback f a b g) (p : A _⦋0⦌) :
    (baseChange w p).hom ≫ (fibre b (g.app _ p)).ι = (fibre a p).ι ≫ f :=
  (pasted w p).isoIsPullback_hom_fst _ _ (square b _)

end Vertex

end
end WeakUnits.Geometry.Sites.Skeleton
