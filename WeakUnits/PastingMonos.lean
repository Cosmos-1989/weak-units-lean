module
public import WeakUnits.WalkingClasses

@[expose] public section

/-! # Pasting two horizontal subobjects and transporting lifting problems -/

namespace WeakUnits.Rezk.Kan.PastingMonos
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {S A B R : Space.{0} n} {U : Space.{u} n} {V : Space.{v} n}
    {i : Hom S A} {j : Hom S B} {a : Hom A R} {b : Hom B R}

structure UnionSquare (i : Hom S A) (j : Hom S B) (a : Hom A R) (b : Hom B R) : Prop where
  left : Mono a
  right : Mono b
  comm : i.comp a = j.comp b
  meet : ∀ {p k} (x : A.pt p k) (y : B.pt p k), a.app x = b.app y →
    ∃ t : S.pt p k, i.app t = x ∧ j.app t = y
  cover : ∀ {p k} (t : R.pt p k),
    (∃ x : A.pt p k, a.app x = t) ∨ ∃ y : B.pt p k, b.app y = t

namespace UnionSquare
variable (h : UnionSquare i j a b)

include h in
theorem paste (f : Hom A U) (g : Hom B U) (e : i.comp f = j.comp g) :
    ∃ u : Hom R U, a.comp u = f ∧ b.comp u = g := by
  have ok {p k} (x : A.pt p k) (y : B.pt p k) (t : a.app x = b.app y) :
      f.app x = g.app y := by
    obtain ⟨z,rfl,rfl⟩ := h.meet x y t
    exact app_eq e z
  have data {p k} (t : R.pt p k) : ∃ u : U.pt p k,
      (∀ x : A.pt p k, a.app x = t → u = f.app x) ∧
      (∀ y : B.pt p k, b.app y = t → u = g.app y) := by
    rcases h.cover t with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨f.app x,fun _ r => congrArg f.app (h.left _ _ r.symm),fun y r => ok x y r.symm⟩
    exact ⟨g.app y,fun x r => (ok x y r).symm,fun _ r => congrArg g.app (h.right _ _ r.symm)⟩
  refine ⟨⟨fun t => (data t).choose,?_⟩, Hom.ext (fun x => (data _).choose_spec.1 x rfl),
    Hom.ext (fun y => (data _).choose_spec.2 y rfl)⟩
  intro p q k l c s t
  rcases h.cover t with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [(data _).choose_spec.1 x rfl]
    exact ((data _).choose_spec.1 _ (a.nat c s x)).trans (f.nat c s x)
  rw [(data _).choose_spec.2 y rfl]
  exact ((data _).choose_spec.2 _ (b.nat c s y)).trans (g.nat c s y)

include h in
theorem lift {p : Hom U V} (k : Tree.Orthogonal j p) : Tree.Orthogonal a p := by
  intro f g e
  have m : (i.comp f).comp p = j.comp (b.comp g) :=
    (congrArg (Hom.comp i) e).trans (congrArg (fun t => Hom.comp t g) h.comm)
  obtain ⟨t,s,u⟩ := k _ _ m
  obtain ⟨w,l,r⟩ := h.paste f t s.symm
  refine ⟨w,l,Hom.ext ?_⟩
  intro q z x
  rcases h.cover x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (congrArg p.app (app_eq l x)).trans (app_eq e x)
  exact (congrArg p.app (app_eq r x)).trans (app_eq u x)

include h in
theorem change (d : Trivial (restrict j U)) : Trivial (restrict a U) :=
  (restrict_criterion _ _).mpr fun t => h.lift ((restrict_criterion _ _).mp d t)

end UnionSquare

end
end WeakUnits.Rezk.Kan.PastingMonos
