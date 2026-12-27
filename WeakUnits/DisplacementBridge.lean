module
public import WeakUnits.PivotFrame

@[expose] public section

/-! # The three components of a product between two displaced cuts -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

/-- `X` is an actual factor followed by the suffix with frame `B`.
    The enclosing suffix has frame `C`. Between their displaced
    positions lies the row `F`. -/
structure Bridge (i j : Nat) (X : Triple G) (B C F : Triple (Adjoin G)) : Prop where
  gap : i < j
  left : Outer s.padding X.left B.left C.left F.left
  right : Outer s.padding X.right B.right C.right F.right
  mid : Vt (s.subst.act X.mid) B.mid C.mid
  segment : Sheet s.label 0 B.mid.tgt i (j-i) F.mid

namespace Bridge
variable {s : Pivot G}

theorem unique (p : s.Bridge i j X B C F) (q : s.Bridge i j X B P Q) : C = P ∧ F = Q := by
  obtain ⟨a,b⟩ := p.left.unique q.left
  obtain ⟨c,d⟩ := p.right.unique q.right
  exact ⟨Triple.ext a (p.mid.unique q.mid) c,Triple.ext b (p.segment.unique q.segment) d⟩

theorem aligned (p : s.Bridge i j X B C F) : Aligned X B :=
  ⟨p.left.boundary.1,p.mid.vertical.2.1,p.right.boundary.1⟩

theorem inputs_same (p : s.Bridge i j X B C F) :
    inputs C.left = inputs X.left ∧ C.mid.src = X.mid.src ∧ inputs C.right = inputs X.right :=
  ⟨p.left.boundary.2,p.mid.vertical.1,p.right.boundary.2⟩

theorem make (p : Aligned X B) (r : Ready s.padding X.left)
    (t : Ready s.padding X.right) (h : i < j) : ∃ C F, s.Bridge i j X B C F := by
  obtain ⟨l,a,u⟩ := Outer.make r p.left
  obtain ⟨w,b,v⟩ := Outer.make t p.right
  obtain ⟨m,e⟩ := Product.down (x := s.subst.act X.mid) (y := B.mid) p.mid
  obtain ⟨k,g⟩ := Sheet.exists_sheet s.label 0 B.mid.tgt i (Nat.sub_pos_of_lt h)
  exact ⟨⟨l,m,w⟩,⟨a,k,b⟩,h,u,v,e,g⟩

theorem square (p : s.Bridge i j X B C F) :
    ∃ Q, Stack (X.image s.subst) (s.filled j B) Q ∧ Stack (s.filled i C) F Q := by
  obtain ⟨l,a,b⟩ := p.left.square
  obtain ⟨r,c,d⟩ := p.right.square
  have h := Back.prepend p.mid (Back.capped s.label j B.mid)
  have u := p.segment
  rw [← p.mid.vertical.2.2] at u
  exact ⟨⟨l,_,r⟩,⟨a,h,c⟩,b,Back.segment p.gap u,d⟩

theorem fill (p : s.Bridge i j X B C F) (u : X.Total a) (v : (s.filled j B).Total e) :
    ∃ d g h, (s.filled i C).Total d ∧ F.Total g ∧ Vt (s.subst.act a) e h ∧ Vt d g h := by
  obtain ⟨_,k,t⟩ := p.square
  have f := u.image s.subst
  obtain ⟨_,w⟩ := k.from_top f
  obtain ⟨_,_,l,r,q⟩ := t.split w
  exact ⟨_,_,_,l,r,k.total f v w,q⟩

theorem compose (p : s.Bridge i j X B C F) (q : s.Bridge j k Y A B Q) :
    ∃ Z T, Stack X Y Z ∧ Stack F Q T ∧ s.Bridge i k Z A C T := by
  obtain ⟨l,a,pl,ql,h⟩ := p.left.compose q.left
  obtain ⟨r,b,pr,qr,w⟩ := p.right.compose q.right
  obtain ⟨z,e⟩ := Product.down (x := X.mid) (y := Y.mid)
    (p.mid.vertical.2.1.trans q.mid.vertical.1)
  have t := p.segment
  rw [q.mid.vertical.2.2] at t
  obtain ⟨u,v,g⟩ := Back.compose p.gap q.gap t q.segment
  exact ⟨⟨l,z,r⟩,⟨a,u,b⟩,⟨pl,e,pr⟩,⟨ql,v,qr⟩,Nat.lt_trans p.gap q.gap,h,w,
    (s.subst.products e).unassoc q.mid p.mid,g⟩

end Bridge

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
