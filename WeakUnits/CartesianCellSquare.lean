module
public import WeakUnits.CartesianCellLayer

@[expose] public section

/-! # Base change of a layer along a square of lower skeleta -/
namespace WeakUnits.Cells.BaseChange
open Theta.Indexed.Bundle (Total move packed)
open Step (nextMap)
variable {R S T U : Type} {d : Nat} {F : Signature R d} {G : Signature S d}
    {H : Signature T d} {K : Signature U d}
    {W : Layer F} {X : Layer G} {Y : Layer H} {Z : Layer K}
    {l : FaceMap F G} {r : FaceMap F H} {f : FaceMap G K} {g : FaceMap H K}

/-- The square is cartesian separately over each specified boundary.
Equality of the images is expressed in the total space of the common target. -/
structure Square (l : FaceMap F G) (r : FaceMap F H) (p : Step f X Z) (q : Step g Y Z) where
  src : Layer F
  fst : Step l src X
  snd : Step r src Y
  comm : (fst.seq p).pack = (snd.seq q).pack
  full : ∀ a (x : X.X (l.map a)) (y : Y.X (r.map a)),
    move p ⟨_,x⟩ = move q ⟨_,y⟩ → ∃ z, fst.val a z = x ∧ snd.val a z = y
  joint : ∀ a (z w : src.X a), fst.val a z = fst.val a w → snd.val a z = snd.val a w → z = w

variable {A B : Layer F} {s t : FaceMap F K}

def common (p : Step s A Z) (q : Step t B Z) (h : s = t) :
    Square (FaceMap.ident F) (FaceMap.ident F) p q := by
  subst t
  refine ⟨pairs p q,left p q,right p q,commute p q,?_,?_⟩
  · intro a x y e
    exact ⟨⟨(x,y),eq_of_heq (Sigma.mk.inj e).2⟩,rfl,rfl⟩
  · intro a z w e k
    exact Subtype.ext (Prod.ext e k)

def square (l : FaceMap F G) (r : FaceMap F H)
    (p : Step f X Z) (q : Step g Y Z) (h : l.seq f = r.seq g) : Square l r p q := by
  let a := (l.finish X).toStep
  let b := (r.finish Y).toStep
  let c := common (a.seq p) (b.seq q) h
  exact ⟨c.src,c.fst.seq a,c.snd.seq b,c.comm,c.full,c.joint⟩

namespace Square
variable {p : Step f X Z} {q : Step g Y Z} (k : Square l r p q)

theorem next : k.fst.next.seq p.next = k.snd.next.seq q.next :=
  congrArg nextMap k.comm

theorem at_pair (a) (x : k.src.X a) :
    move p ⟨_,k.fst.val a x⟩ = move q ⟨_,k.snd.val a x⟩ :=
  congrArg (fun e : Step.Bundle k.src Z => move e.2 ⟨a,x⟩) k.comm

end Square

end WeakUnits.Cells.BaseChange
