module
public import WeakUnits.ProperStringBound

@[expose] public section

/-! # One optimal padding gives a bounded contraction and a strict decrease on every subword -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel Ribbon PathCode Paths Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {a b : Sigma G}
noncomputable section
def Insertions (R : Amount G) (f : Subst G (Adjoin G)) :=
  ∀ {w} (g : G w), Adjoin.Made R g (f.act (Tile.symbol g))

def Plan (x : Tile G) (R : Amount G) :=
  ∃ a b, Ends (widths E) x a b ∧ Earlier (widths E) x a b ∧
    Minimum (widths E) x (Arms.total (widths E) x a b) ∧
    R = Shield.policy (widths E) x a b ((Weight.all G).count x + 2)

def Effect (x : Tile G) (f : Subst G (Adjoin G)) :=
  Simple (f.act x) ∧ Seamless (f.act x) ∧
  number (widths E) (f.act x) = number (widths E) x ∧
  (∀ n, Minimum (widths E) (f.act x) n ↔ Minimum (widths E) x n) ∧
  (∀ q, Subword q (f.act x) → q ≠ f.act x → Smaller (widths E) x q) ∧
  ∃ c : StringOf (f.act x),
    Steps x (f.act x) ((Weight.all G).count x + 1) (replace f) (fun _ => c)

theorem effect (h : Seamless x) (d : 2 ≤ number (widths E) x)
    (l : Shield.Pair (widths E) x a b)
    (m : least (widths E) x = Arms.total (widths E) x a b) :
    Effect x (Pivot.subst ⟨x,a,b,l⟩) := by
  let p : Pivot G := ⟨x,a,b,l⟩
  have s : Simple (p.subst.act x) := Padding.simple_pad _ l.simple
  have v := p.subst.seamless_image (widths E) (Adjoin.controlled _).unsplit h
  have t := p.subst.number_image (widths E) (Adjoin.controlled _).count x
  have r : least (widths E) (p.subst.act x) = least (widths E) x :=
    Padding.invariant p.M l m.symm
  refine ⟨s,v,t,fun i => ?_,fun _ j k => proper_bound _ l.simple s v (by omega) t r j k,?_⟩
  · exact (minimum_iff _ s).trans ((iff_of_eq (congrArg (i = ·) r)).trans
      (minimum_iff _ l.simple).symm)
  rw [Weight.total]
  exact strings _ p.tileSlide.slide h d

/-- The alphabet is already named. Both the numerical and the homotopy
conclusions use this one substitution, even for repeated refinements. -/
theorem lemma_10_3 (x : Tile G) (s : Simple x) (h : Seamless x)
    (d : 2 ≤ number (widths E) x) :
    ∃ (R : Amount G) (f : Subst G (Adjoin G)), Plan x R ∧ Insertions R f ∧ Effect x f := by
  obtain ⟨a,b,l,m⟩ := minimum_pair s h d
  let p : Pivot G := ⟨x,a,b,l⟩
  refine ⟨p.padding,p.subst,⟨a,b,of_pair l,l.order,(minimum_iff _ s).mpr m.symm,?_⟩,
    fun g => Adjoin.made _ g,effect h d l m⟩
  rw [Weight.total]

end
end WeakUnits.Cells.Plane.Tiling
