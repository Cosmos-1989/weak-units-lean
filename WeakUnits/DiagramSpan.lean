module
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # A single strict common refinement of a pair of small relative diagrams -/

namespace WeakUnits.Ordinary
noncomputable section
variable {I J : Relative.{0,0}} {C D : Relative.{1,0}}
    {A B E : RelFun I C}

def DiagramSpan (A B : RelFun I C) : Prop :=
  ∃ M : RelFun I C, Nonempty (Change M A) ∧ Nonempty (Change M B)

def Change.post (t : Change A B) (F : RelFun C D) : Change (A.follow F) (B.follow F) where
  val x := F.map (t.val x)
  weak x := F.weak _ (t.weak x)
  natural f := (F.mul _ _).symm.trans ((congrArg F.map (t.natural f)).trans (F.mul _ _))

def Change.pre (t : Change A B) (u : RelFun J I) : Change (u.follow A) (u.follow B) where
  val x := t.val (u.obj x)
  weak x := t.weak (u.obj x)
  natural f := t.natural (u.map f)

theorem DiagramSpan.zigzag (h : DiagramSpan A B) : Zigzag A B := by
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := h
  exact .join (.rev (.step l)) (.step r)

theorem DiagramSpan.post (h : DiagramSpan A B) (F : RelFun C D) :
    DiagramSpan (A.follow F) (B.follow F) := by
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := h
  exact ⟨M.follow F,⟨l.post F⟩,⟨r.post F⟩⟩

theorem DiagramSpan.pre (h : DiagramSpan A B) (u : RelFun J I) :
    DiagramSpan (u.follow A) (u.follow B) := by
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := h
  exact ⟨u.follow M,⟨l.pre u⟩,⟨r.pre u⟩⟩

theorem DiagramSpan.descend {F : RelFun C D} {G : RelFun D C}
    (e : F.follow G = RelFun.identity C) (h : DiagramSpan (A.follow F) (B.follow F)) :
    DiagramSpan A B := by
  have b : DiagramSpan (A.follow (F.follow G)) (B.follow (F.follow G)) := h.post G
  rw [e] at b
  exact b

end
end WeakUnits.Ordinary
