module
public import WeakUnits.DirectGlobeLabels
public import WeakUnits.RecognizedHoms
public import WeakUnits.UnitComponents

@[expose] public section

/-! # Preserving the complete relation on each set of parallel labels -/

namespace WeakUnits.Theta.Direct
open Site Positive Cells.Algebraic
open Ordinary (RelFun)
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Labels (FamilyOf Correct ClassOf Related point atObj down)
open Labels.Joint (individual)
open Realization (insert realize Pointwise)
namespace GlobeLabels
variable {B : Type} {d n : Nat} {S : Signature B d}

/-- A labelling agreeing on every shape with a pointwise equivalence
out of the marked realization. -/
def Matched {N : System S (site n)} (D : FamilyOf N) {Y : B → Pre (theta n)}
    (q : ∀ a, Mor (N.space a) (restrict (site n) (Y a))) : Prop :=
  ∀ a, ∃ f : Transform (realize (D a)) (Y a), Pointwise f ∧
    (insert (D a)).seq (arrow (site n) f) = q a

theorem transport {K L : Pasting.Simp} {g : Pasting.Map K L} (w : Pasting.HEquiv g)
    {I : Type} {x : I → K.obj 0} {y : I → L.obj 0}
    (e : ∀ i, g.app (x i) = y i) (s : ∀ v, ∃ i, K.cls (x i) = K.cls v) :
    StrictMap.OnFibre y (fun i j => K.cls (x i) = K.cls (x j)) (Pasting.ConnectedBy L) := by
  constructor
  · intro i j
    rw [← e i,← e j,Pasting.connectedBy_iff]
    exact ⟨fun h => congrArg g.components h,w.one⟩
  intro v
  obtain ⟨u,r⟩ := w.onto v
  obtain ⟨i,h⟩ := s u
  refine ⟨i,Pasting.connectedBy_iff.mpr ?_⟩
  rw [← e i]
  exact (congrArg g.components h).trans r

variable {A : Layer S} {N : System A.next (site n)} {h : d < 4}
    {D : FamilyOf (n := n+1) (extend h N)} {Y : B → Pre (theta (n+1))}
    {q : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (Y a))}

def names (q : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (Y a))) :
    Names A Y := fun b => point (q b)

theorem read_step (m : Matched D q) {R : Parallel A} (r : Related D = R) :
    Reads R (names q) := by
  subst R
  intro a
  obtain ⟨f,w,e⟩ := m a
  exact transport (w (theta (n+1)).pt) (x := fun i => atObj D i)
    (fun i => congrArg (fun p : Mor ((extend h N).space a) (restrict (site (n+1)) (Y a)) =>
      (Mor.val p (theta (n+1)).pt).app (m := 0) (String.point N i)) e)
    (Labels.dense (D a))

theorem descend (m : Matched D q) (k : ∀ a, Outer.CompleteSegal (Y a)) (c : Correct D) :
    Matched (down D) (individual q) := by
  intro b
  obtain ⟨f,w,e⟩ := m b.wall
  have t : Pointwise (Recognition.homMap q b e) :=
    (Outer.DK.specified f (Recognition.vertices q b e b.src)
      (Recognition.vertices q b e b.tgt)).mp
        (((Outer.DK.criterion f (Realization.complete _) (k _)).mp w).2 _ _)
  exact ⟨_,fun v => (c b v).comp (t v),Recognition.hom_square q b e⟩

theorem read_last {N : System S (site 0)} {F : FamilyOf N} {Z : B → Pre (theta 0)}
    {p : ∀ a, Mor (N.space a) (restrict (site 0) (Z a))} (m : Matched F p) :
    Reads (A := N.atShape (theta 0).pt) (Y := Z) (fun _ => Eq)
      (fun b => ((p b).val (theta 0).pt).app) := by
  rw [← Labels.ground_eq F]
  intro a
  obtain ⟨f,w,e⟩ := m a
  exact transport (w (theta 0).pt) (x := fun i => Labels.entry F i)
    (fun i => congrArg (fun u : Mor (N.space a) (restrict (site 0) (Z a)) =>
      (Mor.val u (theta 0).pt).app (m := 0) i) e)
    (Labels.covers_point F a)

end GlobeLabels
end
end WeakUnits.Theta.Direct
