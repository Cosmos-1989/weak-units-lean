module
public import WeakUnits.NamedPresentations

@[expose] public section

/-! # Comparison data on the inverse image of a factor-closed family -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

variable (f : Site.NatMap P Q) {A : Cell Q → Prop} (d : Closed A)
    {Y : Pre (siteCat n)}

def inverse (A : Cell Q → Prop) (x : Cell P) := A (f.app x)

include d in
theorem closed_inverse : Closed (inverse f A) :=
  fun _ _ h => d (direct_image f h)

theorem on_inverse (s : P.obj a) (h : (sections (closed_inverse f d)).has s) :
    (sections d).has (f.app s) :=
  ⟨h.1,fun u => (congrArg A (natural_total f u s)).mp (h.2 u)⟩

def pulledMap {m} (e : (space (sections d) Y).obj m) :
    (space (sections (closed_inverse f d)) Y).obj m where
  val s h := e.val _ (on_inverse f d s h)
  natural g s h :=
    (e.congr _ ((sections d).stable g (on_inverse f d _ h)) (f.natural g s)).trans
      (e.natural g _ _)

end Term

end
end WeakUnits.Theta.Positive.PureSite
