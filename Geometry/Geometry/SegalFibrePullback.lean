module
public import Geometry.SegalFibres

@[expose] public section

/-! # The strict tuple fibre is the categorical pullback of the actual vertex evaluation -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan (Fibrant Invertible)
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace SegalFibre
variable {m n k : ℕ} {X Y Z : Space.{1} 1} {K : SSet.{1}}

open Limits

abbrev vertices (X : Space.{1} 1) (m : ℕ) :=
  ∏ᶜ (fun _ : Fin (m+1) => row X 0)

def eval (X : Space.{1} 1) (m : ℕ) : row X m ⟶ vertices X m :=
  Pi.lift (fun i => atIndex X i)

def tuple (a : Tuple X m) : ⊤_ SSet.{1} ⟶ vertices X m :=
  Pi.lift (fun i => SSet.const (Y := row X 0) (a i))

theorem fixed_eq (a : Tuple X m) (g : K ⟶ row X m) (u : K ⟶ ⊤_ SSet.{1}) :
    g ≫ eval X m = u ≫ tuple a ↔ SSet.Subcomplex.range g ≤ fixed X a := by
  have j (i : Fin (m+1)) : eval X m ≫ Pi.π _ i = atIndex X i := by simp [eval]
  have k (i : Fin (m+1)) : tuple a ≫ Pi.π _ i = SSet.const (Y := row X 0) (a i) := by
    simp [tuple]
  constructor
  · intro h
    rintro p _ ⟨x,rfl⟩
    apply (membership a p _).mpr
    intro i
    have e := congrArg (fun f => f ≫ Pi.π (fun _ : Fin (m+1) => row X 0) i) h
    erw [Category.assoc,Category.assoc,j,k,SSet.comp_const] at e
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app e p) x
    exact z
  intro h
  apply Pi.hom_ext
  intro i
  erw [Category.assoc,Category.assoc,j,k,SSet.comp_const]
  apply SSet.hom_ext
  intro p
  apply ConcreteCategory.hom_ext
  intro x
  exact (membership a p _).mp (h p ⟨x,rfl⟩) i

theorem isPullback (a : Tuple X m) :
    IsPullback (fixed X a).ι (Limits.terminal.from (strings X a)) (eval X m) (tuple a) := by
  have c : (fixed X a).ι ≫ eval X m = Limits.terminal.from (strings X a) ≫ tuple a := by
    apply (fixed_eq _ _ _).mpr
    rintro p _ ⟨x,rfl⟩
    exact x.property
  have w (s : PullbackCone (eval X m) (tuple a)) :=
    (fixed_eq a s.fst s.snd).mp s.condition
  refine ⟨⟨c⟩,⟨PullbackCone.IsLimit.mk c (fun s => SSet.Subcomplex.lift s.fst (w s))
    (fun s => SSet.Subcomplex.lift_ι s.fst (w s)) (fun _ => Limits.terminal.hom_ext _ _) ?_⟩⟩
  intro s f h _
  exact (cancel_mono (fixed X a).ι).mp (h.trans (SSet.Subcomplex.lift_ι _ (w s)).symm)

end SegalFibre
end
end WeakUnits.Geometry.Bisimplicial
