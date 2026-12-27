module
public import WeakUnits.PositiveBoundaryLabels

@[expose] public section

/-! # The component conditions are unchanged by positive weak equivalences -/
namespace WeakUnits.Cells.Native.Recognition.PositiveFamily
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open GlobeTest (Obj space Good transfer)
open Disks (globes)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {E F : B → Space (site n)} {M : System S (site n)}
    (q : ∀ a, Mor (M.space a) (E a))
    (p : ∀ a, Mor (M.space a) (F a))

def label (a) (t : (M.atShape (theta n).pt).X a) :=
  ((q a).val (theta n).pt).app (m := 0) t

def Hits := ∀ a (y : ((E a).obj (theta n).pt).obj 0), ∃ t,
  ((E a).obj (theta n).pt).cls (label q a t) = ((E a).obj (theta n).pt).cls y

def Separates := ∀ a, Function.Injective (fun t => ((E a).obj (theta n).pt).cls (label q a t))

variable (g : ∀ a, Mor (E a) (F a)) (e : ∀ a, (q a).seq (g a) = p a)
    (we : ∀ a, (g a).Weak)

include e in
theorem square (a) (t : (M.atShape (theta n).pt).X a) :
    ((g a).val (theta n).pt).app (label q a t) = label p a t :=
  congrArg (fun l : Mor (M.space a) (F a) => (l.val (theta n).pt).app (m := 0) t) (e a)

include e we

theorem hit_iff : Hits q ↔ Hits p := by
  constructor
  · intro b a y
    obtain ⟨x,r⟩ := (we a (theta n).pt).onto y
    obtain ⟨v,l⟩ := b a x
    exact ⟨v,by rw [← square q p g e]; exact (congrArg ((g a).val _).components l).trans r⟩
  intro b a y
  obtain ⟨v,l⟩ := b a (((g a).val _).app y)
  rw [← square q p g e] at l
  exact ⟨v,(we a _).one l⟩

theorem separates_iff : Separates q ↔ Separates p := by
  constructor
  · intro b a u v t
    dsimp only at t
    rw [← square q p g e,← square q p g e] at t
    exact b a ((we a _).one t)
  intro b a u v t
  apply b a
  dsimp only
  rw [← square q p g e,← square q p g e]
  exact congrArg ((g a).val _).components t

omit e we in
theorem exact_iff {Y : B → Pre (theta n)}
    (q : ∀ a, Mor (M.space a) (restrict (site n) (Y a))) :
    Hits q ∧ Separates q ↔ Bijective q := by
  constructor
  · rintro ⟨l,u⟩ a
    refine ⟨u a,fun y => ?_⟩
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    exact l a v
  intro h
  exact ⟨fun a y => (h a).2 _,fun a => (h a).1⟩

end
end WeakUnits.Cells.Native.Recognition.PositiveFamily
