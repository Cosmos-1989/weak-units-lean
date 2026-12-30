module
public import Geometry.ActivePairIsomorphism
public import WeakUnits.FreeErasure

@[expose] public section

/-! # Isomorphism of attaching pairs under substitution on a free skeleton -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
open CategoryTheory
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open Theta.NerveStep
noncomputable section
variable {n : ℕ} {L X M Y : SetPre (theta n)} {I J : Type}
    {s : NerveStep L X I (topGlobe n).obj} {t : NerveStep M Y J (topGlobe n).obj}
    {f : NatMap X Y} {g : NatMap L M} {e : I → J}
def Pairs (W : Weights s.domain) (V : Weights t.domain) (f : NatMap X Y) : Prop :=
  ∀ (r : X.obj (topGlobe n).obj), ¬ s.domain.has r →
    ¬ t.domain.has (f.app r) ∧
    Nonempty (Arrow.mk (write (W.L r).embed) ≅ Arrow.mk (write (V.L (f.app r)).embed))

theorem under_substitution (W : s.Geometry) (V : t.Geometry)
    (k : Dimension.Effective X) (l : Dimension.Effective Y)
    (d : s.Subst t g e f) (v : Pulls g) :
    Pairs W.weights V.weights f := by
  intro r a
  have b : ¬ t.domain.has (f.app r) := fun z => a ((W.detects_domain V d v r).mp z)
  exact ⟨b,⟨pairIso W.weights V.weights (W.pulls V d v) a b k l (W.suitable.rigid ⟨r,a⟩)⟩⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
