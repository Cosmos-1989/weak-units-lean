module
public import WeakUnits.BinaryThreeCriterion
public import WeakUnits.PureTwoCriterion

@[expose] public section

/-! # Strict selectors in dimension three expressed entirely on cells -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < 4} {j : d+1 < 4}
noncomputable section

variable {Y : Layer K.next} {l : d+2 < 4}

abbrev Faces (d : Nat) := level (Words d)

structure Choice3 (h : d < 4) (j : d+1 < 4) (l : d+2 < 4) (x : A.X a) (Y : Layer K.next) where
  arrows : Step (selectObj x).next (Words d) L
  faces : Step arrows.next (Faces d) K
  cells : Step faces.next (indiscrete (Faces d).next) Y
  units : ∀ b (t : (Words d).X b), Acts L ⟨d,h⟩ rfl (Binary.adjacent2 K Y j l)
    (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d).X b) (q : Cells.Hom (Faces d) t t), Acts K ⟨d+1,j⟩ rfl
    (Adjacent Y ⟨d+2,l⟩ rfl (fun _ => Eq)) (a := bd x x) (x := arrows.val b t) (faces.val (bd t t) q)
  top : ∀ b (q : (Faces d).X b), Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq)
    (a := arrows.next.map b) (x := faces.val b q) (cells.val (bd q q) ())

variable {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : LayerTest (n := 2) F v.products)

namespace Choice3
variable (r : Choice3 h j l x Y)

include u v in
theorem middle :
    Labels.Preserves (n := 2) (Binary.action2 j l r.cells) (two (Words d) j l) (down F) := by
  refine lift_preserves v.marks (lift_preserves u.marks (fun _ i => Fin.elim0 i) ?_) ?_
  · intro b q _
    unfold IsIdentity
    rw [ground_eq]
    exact r.top b q
  intro b t q
  rw [← String.point_empty q]
  have s := String.point_map (a := bd t t) (topMap r.cells) (q.node 0 (Nat.le_refl _))
  exact (congrArg (IsIdentity (down F) _ _) s).mpr
    ((point_acts (F := down F) (adjacent_last _ u.correct) _).mpr (r.loops b t _))

include u v w in
theorem preserves :
    Labels.Preserves (n := 3) (Binary.action3 h j l r.cells) (J₃ h j l) F := by
  refine lift_preserves w.marks (r.middle u v) (all_word_marks (F := F) _ ?_)
  intro b
  rw [Binary.two_related u v]
  exact r.units b _

def marked : Marking.Hom (J₃ h j l ()) (F a) := arrowAt (r.preserves u v w) ()

abbrev point (j : d+1 < 4) (l : d+2 < 4) :=
  String.point (extend j (extend l (Native.constant (indiscrete (Faces d).next) (site 0)))) (a := ()) ()

theorem picks : ((r.marked u v w).map.val (theta 3).pt).app (m := 0) (point j l) =
    String.point (extend j (extend l (Native.constant Y (site 0)))) x :=
  String.point_map (a := ()) (Binary.action2 j l r.cells) ()

end Choice3

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
