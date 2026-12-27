module
public import WeakUnits.SharedFace

@[expose] public section

/-! # Pulling a diagonal horn back along a pair of maps omitting the same vertex -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

namespace JointHorn
open MG.Inner (horn)
open MG.Pin (Miss)
variable {i j t : Fin (n+1)}

abbrev firstHorn (i : Fin (n+1)) := (Horns.horn i).obj

variable (f : Hom (firstHorn i) (diagonal A))

def inHorn (h : j ≠ i) {d : Delta l n} (u : Miss d j.val) : (firstHorn i).pt () l :=
  ⟨d,j,h,fun x e => u x (congrArg Fin.val e)⟩

def raw (h : j ≠ i) (a : Delta m n) (b : Delta k n) : A.pt (m,()) k :=
  A.res (horizontalOp a) b (f.app (inHorn h (avoid h)))

theorem raw_on (h : j ≠ i) {d : Delta l n} (u : Miss d j.val)
    (a : Delta m l) (b : Delta k l) :
    raw f h (a.comp d) (b.comp d) =
      A.res (horizontalOp a) b (f.app (inHorn h u)) := by
  have e : (firstHorn i).res () d (inHorn h (avoid h)) = inHorn h u := Subtype.ext (keep h d u)
  have v := f.nat (p := ()) () d (inHorn h (avoid h))
  rw [e] at v
  exact (A.comp (horizontalOp a) (horizontalOp d) b d (f.app (inHorn h (avoid h)))).symm.trans
    (congrArg (A.res (horizontalOp a) b) v.symm)

theorem agree {a : Delta m n} {b : Delta k n} (l : j ≠ i) (r : t ≠ i)
    (u : Miss a j.val) (v : Miss b j.val) (w : Miss a t.val) (z : Miss b t.val) :
    raw f l a b = raw f r a b := by
  obtain ⟨d,s,q,ha,hb⟩ := joint l r u v w z
  rw [← ha,← hb,raw_on f l s,raw_on f r q]
  rfl

def value {a : Delta m n} {b : Delta k n} (w : Common i a b) :=
  raw f w.choose_spec.1 a b

theorem value_eq {a : Delta m n} {b : Delta k n} (w : Common i a b)
    (h : j ≠ i) (u : Miss a j.val) (v : Miss b j.val) : value f w = raw f h a b :=
  agree f _ h w.choose_spec.2.1 w.choose_spec.2.2 u v

theorem natural {a : Delta m n} {b : Delta k n} (w : Common i a b)
    (d : Delta l m) (s : Delta r k) :
    value f (w.pre d s) = A.res (horizontalOp d) s (value f w) := by
  obtain ⟨j,h,u,v⟩ := w
  erw [value_eq f _ h (fun x => u (d.app x)) (fun x => v (s.app x)),value_eq f _ h u v]
  exact (A.comp (horizontalOp d) (horizontalOp a) s b _).symm

def paint : Hom (shared i).obj A where
  app x := value f x.property
  nat a b x := natural f x.property a.1 b

end JointHorn
end Embedding
end
end WeakUnits.Rezk.Kan
