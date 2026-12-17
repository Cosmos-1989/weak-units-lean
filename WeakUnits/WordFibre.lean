module
public import WeakUnits.WordNerve
public import WeakUnits.PlaneCones

@[expose] public section

/-! # Subdivision fibres of the typed path nerve and its pasting test -/
namespace WeakUnits.Rewriting.Incidence
open Theta Site Collapse Interval Join CutMaps
variable {E : Type} {G : Incidence E} {r : Globe₁ G}

abbrev WordFibre {G : Incidence E} (r : Globe₁ G) := Fibre G.nerve₁ r

namespace WordFibre
noncomputable def erase (p : WordFibre r) : Column G.paths r.total :=
  ⟨Shape.len p.shape,p.label,(G.criterion (X := p.shape) _ r).mp p.over,
    (ordinary_iff (X := p.shape) (A := G.paths)).mp p.nd⟩

theorem rigid (r : Globe₁ G) : Fibre.Rigid G.nerve₁ r := by
  intro p q f g u v h k
  exact OrdinalShape.ext (G.length.active_unique (erase q).pos u.1 v.1 (h.trans k.symm))

noncomputable def build (u : Column G.paths r.total) : WordFibre r :=
  ⟨OrdinalShape.std u.n,u.path,(ordinary_iff (X := OrdinalShape.std u.n)).mpr u.pos,
    (G.criterion (X := OrdinalShape.std u.n) _ r).mpr u.total⟩

noncomputable def forget (r : Globe₁ G) :
    OrderIso (Fibre.all G.nerve₁ r) (Column.bases G.paths r.total) where
  to := erase
  reflect p q := by
    constructor
    · rintro ⟨f,h,k⟩
      exact ⟨Hom.outer f,h.1,k⟩
    rintro ⟨f,h,k⟩
    exact ⟨OrdinalShape.map p.shape q.shape f,(OrdinalShape.active_iff _).mpr h,k⟩
  inj := by
    intro p q e
    exact congrArg (build (r := r)) e
  onto u := ⟨build u,rfl⟩

end WordFibre

theorem word_cones {a : Arrow G} (h : ¬ G.paths.Idle a)
    (k : ∀ i, a ≠ Arrow.edge G i) : Contracts (Column.bases G.paths a).rest := by
  obtain ⟨p,g,t⟩ := Column.terminal G.rigid G.nested a
  have u : ¬ (Column.bases G.paths a).First p := by
    intro e
    have w := Column.Refines.le (show p.Refines (Column.one h) from e _)
    have m : p.n = 1 := Nat.le_antisymm w (p.positive h)
    let i : Fin p.n := ⟨0,p.positive h⟩
    have v : G.paths.Atom a := (p.only m i) ▸ g i
    obtain ⟨b,r⟩ := atom_edge v h
    exact k b r
  exact terminal ⟨p,u⟩ (fun q => t q.val)

variable (G)
theorem path_proper (r : G.Globe₁)
    (h : ¬ G.edges.generated.has (x := (topGlobe 1).obj) r) :
    Conical (Fibre.proper G.nerve₁ r) ∧ FiniteOrder (Fibre.proper G.nerve₁ r) := by
  have out : ¬ G.grade₁.lower.has (x := (topGlobe 1).obj) r := fun t => h (.inl t)
  have nd : Nondegenerate (Support.thetaSystem 1) G.nerve₁ (x := (topGlobe 1).obj) r :=
    G.grade₁.reduced G.located₁ r out
  have c : ¬ G.paths.Idle r.total := fun e => out ((G.length.zero _).mpr e)
  have k : ∀ i, r.total ≠ Arrow.edge G i := by
    intro i e
    have v : r = G.letter₁ i := Chain.single_ext (e.trans (G.letter₁_val _).symm)
    exact h (.inr ⟨i,(theta 1).unit _,(G.nerve₁.ident (x := (topGlobe 1).obj) (G.letter₁ i)).trans v.symm⟩)
  let F := WordFibre.forget r
  have b := Column.finite G.length G.rigid r.total
  let W := (Fibre.puncture nd (F.finite b)).trans F.rest
  exact ⟨W.conical (conical_of_contracts (word_cones c k)),W.finite (Thin.rest_finite b)⟩

theorem paste₁ {T : Pre (theta 1)} (fib : Descent.Injective T) (ret : LiftsRetracts T)
    (seg : (Support.thetaSystem 1).Segal T) : Exact T G.edges.generated (full G.nerve₁) := by
  apply G.unaryWeights.fibre_test (fun _ => WordFibre.rigid _) (fun _ h => G.preserve₁ h) _ fib ret seg
  intro r h
  have t := G.path_proper r h
  exact ⟨_,⟨OrderIso.refl _⟩,t.1,⟨t.2⟩⟩

end WeakUnits.Rewriting.Incidence
