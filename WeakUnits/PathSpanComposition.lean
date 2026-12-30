module
public import WeakUnits.PathSpanRelative

@[expose] public section

/-! # Composition of spans over an arbitrary index by the path construction -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site Pasting
open Ordinary (Change RelFun Relative Zigzag)
open Rect.Direct (category)
noncomputable section
universe i j
variable {C : Cat} {M : Pre C → Prop} (P : Theory M)
    {I : Ordinary.Relative.{i,j}} {A B E : Ordinary.RelFun I (category M)}
    (l : Ordinary.Change A E) (r : Ordinary.Change B E)
def identity (A : RelFun I (category M)) : Change A A where
  val _ := Transform.id _
  weak _ := (weak_iff P _).mpr fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩
  natural _ := rfl

def follow (a : Change A B) (b : Change B E) : Change A E where
  val x := (a.val x).thenMap (b.val x)
  weak x := (weak_iff P _).mpr fun t =>
    ((weak_iff P _).mp (a.weak x) t).comp ((weak_iff P _).mp (b.weak x) t)
  natural := by
    intro x y f
    exact (congrArg (fun s => Transform.thenMap s (b.val y)) (a.natural f)).trans
      (congrArg (a.val x).thenMap (b.natural f))

def Span (A B : RelFun I (category M)) :=
  ∃ W : RelFun I (category M), Nonempty (Change W A) ∧ Nonempty (Change W B)

include P in
theorem trans (h : Span A B) (k : Span B E) : Span A E := by
  obtain ⟨J,⟨a⟩,⟨b⟩⟩ := h
  obtain ⟨K,⟨c⟩,⟨d⟩⟩ := k
  exact ⟨joined P b c,⟨follow P (projectLeft P b c) a⟩,⟨follow P (projectRight P b c) d⟩⟩

include P in
theorem zigzag : Zigzag A B ↔ Span A B := by
  constructor
  · intro h
    induction h with
    | step e => exact ⟨_,⟨identity P _⟩,⟨e⟩⟩
    | refl F => exact ⟨F,⟨identity P _⟩,⟨identity P _⟩⟩
    | rev _ ih =>
      obtain ⟨J,a,b⟩ := ih
      exact ⟨J,b,a⟩
    | join _ _ i j => exact trans P i j
  rintro ⟨_,⟨a⟩,⟨b⟩⟩
  exact .join (.rev (.step a)) (.step b)

end
end WeakUnits.Theta.Positive.CommonSpan
