module
public import WeakUnits.ImagesOfIdentities

@[expose] public section

/-! # The outer marking is exactly preservation of the realized identity classes -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked)
    (s : (step h A' V).Recursive) (E : Binary h V (f.map a))

def markedOne (a : B) (x : A.X a) :=
  action e (identity (exists_binary r a) r x)

include e in
theorem step_iff :
    (Strict.step (h := h) F p).Marked ↔
      ∀ a (x : A.X a), markedOne r e a x = identity (exists_binary s (f.map a)) s (F.val a x) := by
  constructor
  · intro w a x
    exact action_identity (exists_binary r a) r w s (exists_binary s (f.map a)) x
  intro w
  apply (Strict.marked_cells r s _).mpr
  refine ⟨?_,(Strict.marked_cells r.tail s.tail p).mp e⟩
  intro b y u t
  let D := exists_binary r b
  let E := exists_binary s (f.map b)
  have b' := (weak_iff r D u).mpr t
  exact (weak_iff s E _).mp ((push_test D r e s E y u b').mp (w b y))

include e in
theorem one_per_object :
    (Strict.step (h := h) F p).Marked ↔
      ∀ a (x : A.X a), ∃ u : U.layer.X (bd x x),
        WeakUnit (exists_binary r a) u ∧ WeakUnit (exists_binary s (f.map a)) (image p u) := by
  rw [step_iff r e s]
  constructor
  · intro w a x
    obtain ⟨u,t⟩ := all_weak r (exists_binary r a) x
    exact ⟨u,t,(push_test _ r e s _ x u t).mp (w a x)⟩
  intro w a x
  obtain ⟨u,t,b⟩ := w a x
  exact (push_test _ r e s _ x u t).mpr b

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
