module
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # The lower free nerves as truncations of the final nerve

An arbitrary section belongs to the truncation when all its globular
restrictions have sufficiently low dimension. In a free tower one can
test just its principal arrow, even on a degenerate section.
-/
namespace WeakUnits.Theta.TruncationTest
open Site Collapse Dimension
noncomputable section
variable {n j : Nat} {A B : SetPre (theta n)} {m : NatMap A B}

/-- Test every arrow of the labelling, including composites. -/
def truncation (B : SetPre (theta n)) (j : Nat) : Part B where
  has a := ∀ {g} f, (Support.thetaSystem n).globe g →
    degree B (B.res (x := g) f a) ≤ j
  stable := by
    intro x y f a h g t u
    rw [B.comp]
    exact h _ u

def Bound (m : NatMap A B) (j : Nat) : Prop :=
  ∀ z : B.obj (topGlobe n).obj, (∃ b, m.app b = z) ↔ degree B z ≤ j

def Identifies (m : NatMap A B) (j : Nat) : Prop :=
  ∃ e : SetIso A (truncation B j).asPre, e.to.seq (truncation B j).embed = m

variable {x : (theta n).Obj} (h : ActiveEmbedding m) (w : Bound m j)

theorem Identifies.unique (i : Identifies m j) (a : B.obj x) :
    (truncation B j).has a ↔
      ∃ b, m.app b = a ∧ ∀ c, m.app c = a → c = b := by
  obtain ⟨e,rfl⟩ := i
  constructor
  · intro t
    let z : (truncation B j).asPre.obj x := ⟨a,t⟩
    refine ⟨e.inv.app z,congrArg Subtype.val (e.right z),?_⟩
    intro c v
    have r : e.to.app c = z := Subtype.ext v
    exact (e.left c).symm.trans (congrArg e.inv.app r)
  rintro ⟨b,rfl,_⟩
  exact (e.to.app b).property

include h w in
theorem section_iff (a : B.obj x) :
    (∃ b, m.app b = a) ↔ degree B (total (X := B) a) ≤ j := by
  rw [← w]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,m.natural _ b⟩
  exact h.extend _ ((topGlobe n).active x) a

theorem globe_degree (s : B.obj x) (u : (Support.thetaSystem n).globe x) :
    degree B (total (X := B) s) = degree B s := by
  have p : Split ((topGlobe n).arrow x) := thetaGlobeSplit _ _ u ((topGlobe n).active x)
  obtain ⟨y,q,c,v,k,e⟩ := decompose (S := Support.thetaSystem n) (X := B) s
  refine (reduced (Collapse.compose p v) k ?_).trans (reduced v k e).symm
  rw [← B.comp,e]
  rfl

include h w in
theorem all_iff (a : B.obj x) :
    (truncation B j).has a ↔ degree B (total (X := B) a) ≤ j := by
  refine ⟨fun t => t _ (topGlobe n).globe,?_⟩
  intro t
  obtain ⟨b,rfl⟩ := (section_iff h w a).mpr t
  intro g f u
  let s := B.res f (m.app b)
  rw [← globe_degree s u]
  exact (section_iff h w s).mp ⟨_,m.natural f b⟩

include h w in
theorem identifies : Identifies m j := by
  let F : NatMap A (truncation B j).asPre :=
    { app := fun a => ⟨_,(all_iff h w _).mpr ((section_iff h w _).mp ⟨a,rfl⟩)⟩
      natural := fun f a => Subtype.ext (m.natural f a) }
  have mono (y) : Function.Injective (@F.app y) :=
    fun _ _ t => h.inject (congrArg Subtype.val t)
  have onto (y) (a : (truncation B j).asPre.obj y) : ∃ b, F.app b = a := by
    obtain ⟨b,t⟩ := (section_iff h w a.val).mpr ((all_iff h w a.val).mp a.property)
    exact ⟨b,Subtype.ext t⟩
  exact ⟨F.iso mono onto,rfl⟩

end
end WeakUnits.Theta.TruncationTest

namespace WeakUnits.Rewriting.FreeTower
open Theta Theta.Site Theta.Collapse Theta.Dimension Theta.TruncationTest
open Computad
noncomputable section
variable (X : FreeTower)

abbrev atZero := X.l.seq (X.m.seq X.k)
abbrev atOne := X.m.seq X.k

/-- A genuine generator or composite cannot be lowered by presenting
it as a total arrow on the four-globe. -/
theorem no_lower₁ (a : X.Arrow₁) (h : X.genuine₁ a) :
    ¬ ∃ b, X.atZero.app b = X.ambient₁ a := by
  rw [← X.principal₁]
  intro e
  obtain ⟨b,t⟩ := X.active₀₃.extend _ ((topGlobe 4).active disk₁) _ e
  exact h ⟨b,X.active₁₃.inject t⟩

theorem no_lower₂ (a : X.Arrow₂) (h : X.genuine₂ a) :
    ¬ ∃ b, X.atOne.app b = X.ambient₂ a := by
  rw [← X.principal₂]
  intro e
  obtain ⟨b,t⟩ := X.active₁₃.extend _ ((topGlobe 4).active disk₂) _ e
  exact h ⟨b,X.active₃.inject t⟩

theorem no_lower₃ (a : X.Arrow₃) (h : X.genuine₃ a) :
    ¬ ∃ b, X.k.app b = X.ambient₃ a := by
  rw [← X.principal₃]
  exact fun e => h (X.active₃.extend _ ((topGlobe 4).active disk₃) _ e)

theorem bounds : Bound X.atZero 0 ∧ Bound X.atOne 1 ∧ Bound X.k 2 := by
  have levels (z : X.Top) :
      ((∃ b, X.atZero.app b = z) ↔ degree X.T z ≤ 0) ∧
      ((∃ b, X.atOne.app b = z) ↔ degree X.T z ≤ 1) ∧
      ((∃ b, X.k.app b = z) ↔ degree X.T z ≤ 2) := by
    rcases X.coverage z with ⟨i,rfl⟩ | ⟨a,h,rfl⟩ | ⟨a,h,rfl⟩ | ⟨a,h,rfl⟩
    · rw [X.deg₀]
      exact ⟨iff_of_true ⟨i,rfl⟩ (by decide),iff_of_true ⟨X.l.app i,rfl⟩ (by decide),
        iff_of_true ⟨X.m.app (X.l.app i),rfl⟩ (by decide)⟩
    · rw [X.deg₁ a h]
      refine ⟨iff_of_false (X.no_lower₁ a h) (by decide),?_⟩
      rw [← X.principal₁ a]
      exact ⟨iff_of_true
        ⟨_,X.atOne.natural _ (x := (topGlobe 4).obj) (y := disk₁) a⟩ (by decide),
        iff_of_true ⟨_,X.k.natural _ (y := disk₁) (X.m.app a)⟩ (by decide)⟩
    · rw [X.deg₂ a h]
      have v := X.no_lower₂ a h
      refine ⟨iff_of_false (fun ⟨i,e⟩ => v ⟨X.l.app i,e⟩) (by decide),
        iff_of_false v (by decide),iff_of_true ?_ (by decide)⟩
      rw [← X.principal₂]
      exact ⟨_,X.k.natural _ (y := disk₂) a⟩
    · rw [X.deg₃ a h]
      have v := X.no_lower₃ a h
      exact ⟨iff_of_false (fun ⟨i,e⟩ => v ⟨X.m.app (X.l.app i),e⟩) (by decide),
        iff_of_false (fun ⟨i,e⟩ => v ⟨X.m.app i,e⟩) (by decide),iff_of_false v (by decide)⟩
  exact ⟨fun z => (levels z).1,fun z => (levels z).2.1,fun z => (levels z).2.2⟩

theorem full_three : truncation X.T 3 = full X.T := by
  apply Part.ext
  intro x a
  refine iff_of_true ?_ trivial
  intro g f u
  let s := X.T.res f a
  rw [← globe_degree s u]
  rcases X.coverage (total (X := X.T) s) with ⟨i,h⟩ | ⟨a,t,h⟩ | ⟨a,t,h⟩ | ⟨a,t,h⟩
  · rw [← h,X.deg₀]; decide
  · rw [← h,X.deg₁ a t]; decide
  · rw [← h,X.deg₂ a t]; decide
  · rw [← h,X.deg₃ a t]; decide

theorem section_dimension {x} (a : X.T.obj x) :
    ((truncation X.T 0).has a ↔ degree X.T (total (X := X.T) a) ≤ 0) ∧
    ((truncation X.T 1).has a ↔ degree X.T (total (X := X.T) a) ≤ 1) ∧
    ((truncation X.T 2).has a ↔ degree X.T (total (X := X.T) a) ≤ 2) :=
  ⟨all_iff X.active₀₃ X.bounds.1 a,all_iff X.active₁₃ X.bounds.2.1 a,
    all_iff X.active₃ X.bounds.2.2 a⟩

end
end WeakUnits.Rewriting.FreeTower

namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.TruncationTest
open StrictTower.Computad
noncomputable section
variable (P : Internal.Computad)

/-- Each isomorphism commutes with the actual nerve map to the final
category. In particular it identifies the inclusions of consecutive
stages, including the map out of the freely chosen object skeleton. -/
theorem truncations :
    Identifies ((test.map P.l).seq ((test.map P.m).seq (test.map P.k))) 0 ∧
    Identifies ((test.map P.m).seq (test.map P.k)) 1 ∧
    Identifies (test.map P.k) 2 := by
  let X := P.partitions
  refine ⟨?_,identifies X.active₁₃ X.bounds.2.1,identifies X.active₃ X.bounds.2.2⟩
  obtain ⟨e,t⟩ := identifies X.active₀₃ X.bounds.1
  refine ⟨P.tower.D.chart.symm.trans e,NatMap.ext ?_⟩
  intro x b
  let g := (test.map P.l).seq ((test.map P.m).seq (test.map P.k))
  exact (congrArg (fun f => NatMap.app f (x := x) (P.tower.D.chart.inv.app b)) t).trans
    (congrArg g.app (P.tower.D.chart.right b))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
