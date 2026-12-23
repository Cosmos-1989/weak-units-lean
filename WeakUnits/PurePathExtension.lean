module
public import WeakUnits.PurePathGluing

@[expose] public section

/-! # Extending a path with prescribed endpoints and all prescribed inputs -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
open Pasting.Arc (atEnd)
variable {e : Fin 2 → (Y.obj c).obj 0} {s : Label ((bound n).sk c) (Y.level 1)}
namespace InputPaths
variable (p : InputPaths e s) (r : c ≠ (siteCat n).pt)

include p r in
theorem lift (h : SegalFibrant (system n) Y) :
    ∃ q : (Y.obj c).obj 1, (∀ j, atEnd q j = e j) ∧
      (∀ {a} (f : (siteCat n).hom a c) (k : low n a),
        (Y.act f).app q = lower s f k) ∧
      ∀ i : Port c, (Y.act i.val).app q = p.edge i := by
  have t : TrivialFibration (evaluate Y (union c)) :=
    ((exact_mapping (top (union c))).mpr (enlarged h c)).evaluate_trivial
  obtain ⟨q,u,v⟩ := Pasting.Arc.lift_ends t e (p.glued r) (p.endpoints r)
  exact ⟨q,u,fun f k =>
    (Label.at_eq v f ((membership f r).mpr (.inr k))).trans (p.on_low r f k),
    fun i => (Label.at_eq v i.val (.inl ((system n).coreAt i.property
      (peak_globe n)))).trans (p.on_top r i)⟩

end InputPaths

/-- Transport across the entire specified boundary, including composite faces. -/
def Matched (e : Fin 2 → (Y.obj c).obj 0) (s : Label ((bound n).sk c) (Y.level 1))
    (i : (siteCat n).hom (peak n) c) :=
  ∃ p, Runs e i p ∧ Aligned s i p

theorem composite_path (h : SegalFibrant (system n) Y) (r : c ≠ (siteCat n).pt)
    (rim : ∀ {a} (f : (siteCat n).hom a c) (k : low n a), Runs e f (lower s f k))
    (paths : ∀ i : Port c, Matched e s i.val)
    (m : (siteCat n).hom (peak n) c) : Matched e s m := by
  let p : InputPaths e s :=
    ⟨fun i => Classical.choose (paths i),
      fun i => (Classical.choose_spec (paths i)).1,
      fun i => (Classical.choose_spec (paths i)).2,rim⟩
  obtain ⟨q,u,v,_⟩ := p.lift r h
  refine ⟨(Y.act m).app q,fun j => (Pasting.Arc.natural _ q j).symm.trans
    (congrArg (Y.act m).app (u j)),fun f k => ?_⟩
  exact (Y.comp f m q).trans (v _ k)


end
end WeakUnits.Theta.Positive.PureSite
