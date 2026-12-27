module
public import WeakUnits.ReadingPureLabels
public import WeakUnits.CoherentNaturality

@[expose] public section

/-! # From pure labels to coherent rectangles in all dimensions -/

namespace WeakUnits.Theta.Indexed
open Site Cells Cells.Native
open Positive Positive.PureSite
open Pasting (Simp Arrow Map HEquiv)
noncomputable section

namespace PureRows

variable {n d : Nat} {B : Type} {S : Signature B d}
    (N : System S (site n)) (a : B) {X : Pre (theta n)} {Z : Pre (siteCat n)}

abbrev rows (P : Space (site n)) (Z : Pre (siteCat n)) :=
  Ran.derived (P.pull (Rect.rho n)) ((Augmented.forget Z).pull (rectangles n))

abbrev rowSpace (P : Space (site n)) (X : Pre (theta n)) :=
  Ran.derived (P.pull (Rect.rho n)) ((Positive.restrict (site n) X).pull (Rect.rho n))

/-- Restrict the whole simplicial mapping space to the rectangular
probes, retaining the target on the pure site. -/
def read (Z : Pre (siteCat n)) :
    Map (labels (Native.Diagram.nerve N a) Z) (rows (N.space a) Z) :=
  (pureLabels N a Z).inv.thenMap
    (Ran.coherent (rectangles n) ((N.space a).pull (incl n)) (Augmented.forget Z))

def post (P : Space (site n)) (u : Presents X Z) :
    Map (rowSpace P X) (rows P Z) :=
  (Ran.into (P.pull (Rect.rho n))
    ((Augmented.forgetMap u.compare).pull (rectangles n))).induce

theorem post_equiv (P : Space (site n)) (u : Presents X Z) (k : InjectiveFibrant X) :
    HEquiv (post P u) :=
  Ran.post_equiv _ (b := (Augmented.forgetMap u.compare).pull (rectangles n))
    (fun x => u.equivalence ((rectangles n).obj x))
    (fun _ => object_kan k _) (fun _ => object_kan u.fibrant _)

theorem factor (P : Space (site n)) (Q : Space (site n)) :
    (Ran.pullMap (incl n) P Q).thenMap
      (Ran.coherent (rectangles n) (P.pull (incl n)) (Q.pull (incl n))) =
    Ran.coherent (Rect.rho n) P Q := by
  rw [Ran.factors,Ran.factors]
  rfl

theorem square (u : Presents X Z) :
    (readPure u N a).thenMap (read N a Z) =
      (Ran.coherent (Rect.rho n) (N.space a) (Positive.restrict (site n) X)).thenMap
        (post (N.space a) u) := by
  let P := N.space a
  let Q := Positive.restrict (site n) X
  let b : Mor (Q.pull (incl n)) (Augmented.forget Z) := Augmented.forgetMap u.compare
  have e := Ran.coherent_target (rectangles n) (P.pull (incl n)) b
  rw [← factor]
  apply Map.ext
  intro m q
  exact (congrArg (Ran.coherent (rectangles n) (P.pull (incl n)) (Augmented.forget Z)).app
    ((pureLabels N a Z).left ((u.proj P).app q))).trans
      (congrArg (fun f => Map.app f ((Ran.pullMap (incl n) P Q).app q)) e)

theorem read_equiv (u : Presents X Z) (k : SegalFibrant (Support.thetaSystem n) X) :
    HEquiv (read N a Z) := by
  apply HEquiv.cancel_left (readPure_equiv u k N a)
  rw [square]
  exact (Ran.rect_equiv _ _ k).comp (post_equiv _ u k.injective)

end PureRows
end
end WeakUnits.Theta.Indexed
