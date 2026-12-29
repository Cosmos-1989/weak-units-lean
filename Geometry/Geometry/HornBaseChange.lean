module
public import Geometry.KanQuillenTests
public import Geometry.KanPullback
public import WeakUnits.FrobeniusLifting

@[expose] public section

/-! # Stability of Mathlib anodyne maps under pullback along Kan fibrations -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForHornBaseChange : ModelCategory SSet.{0} := model
variable {A B E D X Y : SSet.{0}} {i : A ⟶ B} {p : E ⟶ B}
  {f : D ⟶ A} {g : D ⟶ E} (w : IsPullback f g i p)

abbrev toFork := Pasting.Fork.pair (extract f) (extract g) (Small.Pullbacks.comm w.w)

theorem inverse_fork :
    ∃ s : Pasting.Map (Pasting.Fork.obj (extract i) (extract p)) (fromSet D),
      (toFork w).thenMap s = Pasting.identity _ ∧ s.thenMap (toFork w) = Pasting.identity _ := by
  obtain ⟨s,r⟩ := Pasting.TrivialFibration.lift_map (Small.Pullbacks.to_fork w) (Pasting.identity _)
  refine ⟨s,Pasting.Map.ext ?_,r⟩
  intro n x
  have e : (toFork w).app (s.app ((toFork w).app x)) = (toFork w).app x :=
    congrArg (fun t => Pasting.Map.app t ((toFork w).app x)) r
  exact Limits.Types.ext_of_isPullback (w.app (op ⦋n⦌)) (congrArg Pasting.Fork.Pair.fst e)
    (congrArg Pasting.Fork.Pair.snd e)

include w in
theorem base_lift (a : SSet.anodyneExtensions i) (k : Fibration p)
    (q : X ⟶ Y) (l : Fibration q) : HasLiftingProperty g q := by
  obtain ⟨m,t⟩ := (acyclic i).mp a
  have n := Sites.PushoutProduct.mono_parameter i m
  have v : Theta.VerticalTest (extract i) :=
    Pasting.KanTest.vertical ((Small.weak_iff i).mp ((weak i).mp t)) n
  obtain ⟨s,b,c⟩ := inverse_fork w
  constructor
  intro x y e
  have u : (s.thenMap (extract x)).thenMap (extract q) =
      (Pasting.Fork.last (extract i) (extract p)).thenMap (extract y) := by
    apply Pasting.Map.ext
    intro j z
    have e' := Small.Pullbacks.comm e.w (s.app z)
    have d : (toFork w).app (s.app z) = z := congrArg (fun r => Pasting.Map.app r z) c
    exact e'.trans (congrArg (extract y).app (congrArg Pasting.Fork.Pair.snd d))
  obtain ⟨r,d,h⟩ := Pasting.Frobenius.pullback_lift (SingleSite.read_horn k)
    (SingleSite.read_horn l) n v _ _ u
  refine ⟨⟨Small.rebuild r,(Small.maps _ _).symm.injective ?_,(Small.maps _ _).symm.injective h⟩⟩
  apply Pasting.Map.ext
  intro j z
  have s' : s.app ((toFork w).app z) = z := congrArg (fun t => Pasting.Map.app t z) b
  exact (congrArg (fun t => Pasting.Map.app t ((toFork w).app z)) d).trans
    (congrArg (extract x).app s')

include w in
theorem pullback_anodyne (a : SSet.anodyneExtensions i) (k : Fibration p) :
    SSet.anodyneExtensions g :=
  fun _ _ q l => base_lift w a k q ((fibration_iff _).mpr l)

end
end WeakUnits.Geometry.KanQuillen
