module
public import WeakUnits.FibreSpanCorrection

@[expose] public section

/-! # Extension along either endpoint of a homotopy -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {A : Simp} {a : Map A B} {u : Map A C} {p : Map X C} {q : Map Y B}

namespace Correspondence
variable (r : Correspondence a u p q)

def forward : Map (Fork.obj u p) (Fork.obj a q) :=
  Fork.pair (Fork.first u p) r.send r.over

def backward : Map (Fork.obj a q) (Fork.obj u p) :=
  Fork.pair (Fork.first a q) r.recover r.under

theorem transfer {s : Map Z (Fork.obj u p)} (h : TrivialFibration s) :
    TrivialFibration (s.thenMap r.forward) := by
  intro T U R j x y l
  have e : x.post s = (y.post r.backward).restr j := by
    apply PartialMap.ext
    intro n z k
    have b := val_eq l z k
    refine Eq.trans ?_ (congrArg r.backward.app b)
    exact Fork.Pair.ext rfl (r.back (s.app (x.val z k))).symm
  obtain ⟨w,t,b⟩ := h j x _ e
  exact ⟨w,t,PartialMap.ext fun z k => (congrArg r.forward.app (val_eq b z k)).trans
    (Fork.Pair.ext rfl (r.forth (y.val z k)))⟩
end Correspondence

open PathObject
namespace Motion
variable {D : Sub B}

/-- A previously extended endpoint, together with a trivial fibration
at each end of the path space, gives the desired cartesian extension. -/
theorem move (v : Room V) (k : Fills p) (s : Sized V p)
    (H : Map D.toSimp (path C)) (i j : Fin 2)
    (t : Extends V D.incl (atTime H j) p) :
    Extends V D.incl (atTime H i) p := by
  obtain ⟨Y,q,l,m,⟨r⟩⟩ := t
  obtain ⟨c⟩ := TrivialFibration.contracts (eval_trivial H i k)
  have z : TrivialFibration ((evaluate H j p).thenMap r.forward) := r.transfer (eval_trivial H j k)
  have e : ∀ {n} (x : (onPath H p).obj n), ((evaluate H i p).app x).fst =
      (((evaluate H j p).thenMap r.forward).app x).fst := fun _ => rfl
  exact Linking.extends_of_correction _ v s m l (Span.correction c _ e z)
end Motion

end
end WeakUnits.Pasting.Horn.Classifier
