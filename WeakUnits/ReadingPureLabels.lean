module
public import WeakUnits.PureStrictMapping
public import WeakUnits.IndexedLabels
public import WeakUnits.PureNativeNerve

@[expose] public section

/-! # Lifting a pure labelling to the full positive site -/

namespace WeakUnits.Theta.Indexed
open Site Cells Cells.Native
open Positive Positive.PureSite
open Pasting (Arrow Simp Map SimpIso HEquiv)
noncomputable section
variable {n d : Nat} {B : Type} {S : Signature B d}
    {N : System S (site n)} {a : B} {X : Pre (theta n)} {Z : Pre (siteCat n)}

/-- The simplices in the mapping space are exactly the pure
labellings, including all higher parameters. -/
def pureLabels (N : System S (site n)) (a : B) (Z : Pre (siteCat n)) :
    SimpIso (((N.space a).pull (incl n)).maps (Augmented.forget Z))
      (labels (Native.Diagram.nerve N a) Z) where
  to := {
    app := fun q => {
      app := by
        rintro (_|x) t
        · cases t
        exact (q.val x).app (t,Arrow.ident _)
      natural := by
        rintro (_|x) (_|y) f t
        · cases t
        · cases f
        · cases t
        exact q.natural f.val f.property (t,Arrow.ident _) }
    natural := by
      intro m l u q
      apply Site.NatMap.ext
      rintro (_|x) t
      · cases t
      exact (q.val x).natural u (t,Arrow.ident _) }
  inv := {
    app := fun q => {
      val := fun x => ⟨fun t => (Z.obj (some x)).act t.2 (q.app (x := some x) t.1),
        fun u t => ((Z.obj _).comp u t.2 _).symm⟩
      natural := fun f h t => (congrArg ((Z.obj _).act t.2)
        (q.natural (Augmented.arr f h) t.1)).trans ((Z.act (Augmented.arr f h)).natural t.2 _).symm }
    natural := fun v _ => Mor.ext fun x _ t => (Z.obj (some x)).comp t.2 v _ }
  left := by
    intro m q
    exact Mor.ext fun x _ t => ((q.val x).natural t.2 (t.1,Arrow.ident _)).symm
  right := by
    intro m q
    apply Site.NatMap.ext
    rintro (_|x) t
    · cases t
    exact (Z.obj _).ident _

def readPure (u : Presents X Z) (N : System S (site n)) (a : B) :=
  (u.proj (N.space a)).thenMap (pureLabels N a Z).to

theorem readPure_equiv (u : Presents X Z) (k : SegalFibrant (Support.thetaSystem n) X)
    (N : System S (site n)) (a : B) : HEquiv (readPure u N a) :=
  (u.mapping k (N.space a)).comp (.of_iso (pureLabels N a Z))

theorem positive_lift (u : Presents X Z) (k : SegalFibrant (Support.thetaSystem n) X)
    (v : NatMap (Native.Diagram.nerve N a) (Z.level 0)) :
    ∃ q : Mor (N.space a) (Positive.restrict (site n) X),
      (labels (Native.Diagram.nerve N a) Z).cls ((readPure u N a).app q.plain) =
        (labels (Native.Diagram.nerve N a) Z).cls v := by
  obtain ⟨q,e⟩ := (readPure_equiv u k N a).onto v
  refine ⟨Mor.forget q,?_⟩
  rw [Mor.plain_forget]
  exact e

end
end WeakUnits.Theta.Indexed
