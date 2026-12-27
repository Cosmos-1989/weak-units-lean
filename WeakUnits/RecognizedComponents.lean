module
public import WeakUnits.FixedUnitCriterion
public import WeakUnits.RealizedPowers

@[expose] public section

/-! # Reading components at the base of a labelled positive diagram -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {M : System S (site n)} {Y : B → Pre (theta n)}
    (q : ∀ a, Mor (M.space a) (restrict (site n) (Y a))) (F : FamilyOf M)

def names (a) (t : (M.atShape (theta n).pt).X a) :=
  ((Y a).obj (theta n).pt).cls (((q a).val (theta n).pt).app (m := 0) t)

def Bijective := ∀ a, Function.Injective (names q a) ∧ Function.Surjective (names q a)

theorem classes (r : Assembly.Realized (F a) (q a))
    (s t : (M.atShape (theta n).pt).X a) :
    ClassOf F a s t ↔ names q a s = names q a t := by
  obtain ⟨_,f,e,z,_⟩ := r
  have u (v : (M.atShape (theta n).pt).X a) :
      ((f.val (theta n).pt).app (entry F v)) = ((q a).val (theta n).pt).app (m := 0) v :=
    congrArg (fun g : Mor (M.space a) (restrict (site n) (Y a)) =>
      (g.val (theta n).pt).app (m := 0) v) z
  unfold names
  rw [← u s,← u t]
  exact ⟨fun w => congrArg (f.val (theta n).pt).components w,(e _).one⟩

theorem onto (r : Assembly.Realized (F a) (q a)) (t : ((Y a).obj (theta n).pt).obj 0) :
    ∃ s, names q a s = ((Y a).obj (theta n).pt).cls t := by
  obtain ⟨_,f,e,z,_⟩ := r
  obtain ⟨v,l⟩ := (e (theta n).pt).onto t
  obtain ⟨s,b⟩ := Labels.covers_point F a v
  have u : (f.val (theta n).pt).app (entry F s) = ((q a).val (theta n).pt).app (m := 0) s :=
    congrArg (fun g : Mor (M.space a) (restrict (site n) (Y a)) =>
      (g.val (theta n).pt).app (m := 0) s) z
  exact ⟨s,(congrArg ((Y a).obj (theta n).pt).cls u.symm).trans
    ((congrArg (f.val (theta n).pt).components b).trans l)⟩

open Pasting (HEquiv)

theorem ground {M : System S (site 0)} {Y : B → Pre (theta 0)}
    {q : ∀ a, Mor (M.space a) (restrict (site 0) (Y a))} (F : FamilyOf M)
    (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Pasting.Truncated ((Y a).obj ()))
    (b : Bijective q) : Assembly.stable F q := by
  refine Assembly.zero _ _ ?_ (fun _ _ => Pasting.discrete_kan _)
    (fun a x => object_kan (k a).fibrant.injective x)
  rintro a ⟨⟩
  let f := (q a).val ()
  let D := (Y a).obj ()
  have e : f.thenMap D.quotient = Pasting.onDiscrete (names q a) := by
    apply Pasting.Map.ext
    intro m v
    exact ((f.thenMap D.quotient).natural (Pasting.Arrow.drop m) v).trans (D.quotient_zero _)
  exact HEquiv.cancel_right (HEquiv.of_trivial (t a)) (by
    rw [e]
    exact (Pasting.discrete_iff _).mpr (b a))

end
end WeakUnits.Cells.Native.Recognition
