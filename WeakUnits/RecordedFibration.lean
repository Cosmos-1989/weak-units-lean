module
public import WeakUnits.SimplicialLabels

@[expose] public section

/-! # Transport of the relative lifting problems along the labelled presentation -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

variable {p : Map X Y} {t : Tags X V} (s : ∀ n, Function.Injective (@(embed p t).app n))
variable {U R : Sub T} {j : Below U R}

def readBack (s : ∀ n, Function.Injective (@(embed p t).app n)) : Map (image p t).toSimp X where
  app z := Classical.choose (onto p t z)
  natural f z := by
    apply s _
    rw [Classical.choose_spec (onto p t _), (embed p t).natural,Classical.choose_spec (onto p t _)]

theorem encoded (z : (image p t).toSimp.obj n) :
    (embed p t).app ((readBack s).app z) = z := Classical.choose_spec (onto p t z)

theorem decoded (x : X.obj n) :
    (readBack s).app ((embed p t).app x) = x := s n (encoded s _)

theorem aligned (z : (image p t).toSimp.obj n) :
    p.app ((readBack s).app z) = (fst (image p t)).app z :=
  congrArg (fst (image p t)).app (encoded s z)

include s in
theorem same_lifts : Lifts (fst (image p t)) j ↔ Lifts p j := by
  constructor
  · intro h a b e
    obtain ⟨q,r,m⟩ := h (a.post (embed p t)) b e
    refine ⟨q.post (readBack s),PartialMap.ext ?_,PartialMap.ext ?_⟩
    · exact fun x k => (congrArg (readBack s).app (val_eq r x k)).trans (decoded s _)
    exact fun x k => (aligned s _).trans (val_eq m x k)
  intro h a b e
  obtain ⟨q,r,m⟩ := h (a.post (readBack s)) b
    (PartialMap.ext fun x k => (aligned s _).trans (val_eq e x k))
  exact ⟨q.post (embed p t),PartialMap.ext fun x k =>
    (congrArg (embed p t).app (val_eq r x k)).trans (encoded s _),m⟩

include s in
theorem same_horns : Fills (fst (image p t)) ↔ Fills p :=
  ⟨fun h n i l k => (same_lifts s).mp (h n i l k),
   fun h n i l k => (same_lifts s).mpr (h n i l k)⟩

include s in
theorem recover (e : Extension (labels V)) (h : Fills p) : KanFibration p :=
  fun j w => (same_lifts s).mp (strong e ((same_horns s).mpr h) j w)

end
end WeakUnits.Pasting.Horn.Classifier
