module
public import Geometry.MappingComparisonChain
public import Geometry.MonicSpanFactor
public import Mathlib.CategoryTheory.Localization.Opposite

@[expose] public section

/-! # Weak changes on any source of marked nerves and detection by all complete targets -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
variable {J : Type 1} [Category.{0} J]
    (E : J ⥤ PositiveDiagram n) (V : MorphismProperty J)
    {F G H : Pairs n ⥤ SSet.{0}} (s : Test F) (t : Test G) (r : Test H)

def ExactSource : Prop :=
  ∀ ⦃X Y : J⦄ (f : X ⟶ Y), V f ↔ sourceWeak n (E.map f)

abbrev arguments := E.op.prod (𝟭 (Targets n))
abbrev joint (n : ℕ) := V.op.prod (targetWeak n)

instance (n : ℕ) : (targetWeak n).ContainsIdentities :=
  ⟨fun i => Cobase.fixed i.obj⟩

def derivedOn (E : J ⥤ PositiveDiagram n) (F : Pairs n ⥤ SSet.{0}) :=
  arguments E ⋙ F ⋙ Small.weak.Q

namespace ExactSource
variable {E V} (u : ExactSource E V)
include u

theorem detects (s : Test F) {X Y : J} (f : X ⟶ Y) :
    V f ↔ ∀ T : Targets n, Equivalent (F.map (atTarget (E.map f) T)) :=
  (u f).trans (s.detects (E.map f))

theorem changes {a b : Jᵒᵖ × Targets n} (f : a ⟶ b) (g : joint V n f) :
    Bivariant.changes n ((arguments E).map f) := ⟨(u f.1.unop).mp g.1,g.2⟩

theorem inverts (s : Test F) : (joint V n).IsInvertedBy (derivedOn E F) :=
  fun _ _ f g => CategoryTheory.Localization.inverts Small.weak.Q Small.weak _
    (s.change _ (u.changes f g)).weak

end ExactSource

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
