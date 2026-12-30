module
public import WeakUnits.EndpointPullback

@[expose] public section

/-! # The based nullhomotopy criterion as injectivity on components -/
namespace WeakUnits.Bar.Diagram.Base
open Pasting Pasting.Fillers Pasting.PathObject
variable {X Z : Simp} {m n : Nat}

theorem injective_of_null (f : Map X Z) (x : X.obj 0) (k : KanObject Z)
    (h : Homotopic f ((terminate X).thenMap (basepoint (f.app x)))) :
    Function.Injective (includeLoops f x).components := by
  let z := f.app x
  let s := (includeLoops f x).thenMap (pullIso f z).inv
  have a : TrivialAction (finish z) f :=
    (action_iff (finish_kan k z) h).mpr (constant_action _ _)
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro i j e
  have r : (obstruction f z).cls (s.app i) = (obstruction f z).cls (s.app j) :=
    congrArg (pullIso f z).inv.components e
  apply (closedIso z).symm.components_one
  exact Arc.to_fibre (v := (closedIso z).inv.app i) (w := (closedIso z).inv.app j)
    (a (s.app i) (s.app j) rfl r)

theorem loops_of_injective (f : Map X Z) (x : X.obj 0)
    (h : Function.Injective (includeLoops f x).components) : NullLoops f x := by
  let z := f.app x
  let p := Fork.last (finish z) f
  let s := (closedIso z).to.thenMap (includeLoops f x)
  have formula (t : (obstruction f z).obj 0) (e : t.snd = x) :
      ∃ u : (between z z).obj 0, u.val = t.fst ∧ s.app u = (pullIso f z).to.app t := by
    have a : (finish z).app t.fst = Z.constant z 0 :=
      t.meet.trans ((congrArg f.app e).trans (Z.constant_zero z).symm)
    exact ⟨⟨_,a⟩,rfl,TrackAt.ext ((X.constant_zero x).trans e.symm) rfl⟩
  intro t e g
  obtain ⟨u,i,r⟩ := formula (resting f x) rfl
  obtain ⟨v,j,b⟩ := formula t e
  have d : (pullPaths f z).cls (s.app u) = (pullPaths f z).cls (s.app v) := by
    rw [r,b]
    exact congrArg (pullIso f z).to.components g
  have c : (between z z).cls u = (between z z).cls v :=
    (closedIso z).components_one (h d)
  have l := Arc.from_fibre c
  change Arc.Rel (finish z) u.val v.val at l
  rw [i,j] at l
  let a : (Arc.fibre p x).toSimp.obj 0 := ⟨resting f x,(X.constant_zero _).symm⟩
  let w : (Arc.fibre p x).toSimp.obj 0 := ⟨t,e.trans (X.constant_zero _).symm⟩
  apply Arc.from_fibre (v := a) (w := w)
  apply HEquiv.one (MappingPath.first_equiv x)
  exact Arc.to_fibre l

/-- A based contraction exists exactly when the fibre inclusion
is injective on components. Only the one indicated fibre needs
contractible components. -/
theorem based_criterion (f : Map X Z) (x : X.obj 0) (h : ∀ t, X.cls x = X.cls t)
    (k : ∀ i, TrivialFibration (ev Z i)) (z : Truncated (closedPaths (f.app x))) :
    (∃ H : Homotopy ((terminate X).thenMap (basepoint (f.app x))) f,
      ∀ (n : Nat) (u : Arrow n 1), H.run (X.constant x n) u = Z.constant (f.app x) n)
    ↔ Function.Injective (includeLoops f x).components := by
  constructor
  · rintro ⟨H,_⟩
    exact injective_of_null f x (of_lifts k) (Homotopic.step H).symm
  exact fun v => (based_null_iff f x h k ((closedIso _).truncated z)).mpr
    (loops_of_injective f x v)

end WeakUnits.Bar.Diagram.Base
