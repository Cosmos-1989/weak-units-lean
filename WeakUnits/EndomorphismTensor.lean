module
public import WeakUnits.OneIntrinsic
public import WeakUnits.ReductionPowers

@[expose] public section

variable {width : Nat}

/-! # The strict tensor on the category of endomorphisms at a fixed cell -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

structure Identities (h : d < width) (j : d+1 < width) (x : A.X a) (K : Layer L.next) where
  id : ∀ p : Cells.Hom L x x, Cells.Hom K p p
  acts : ∀ p, Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) (id p)
  paired : ∀ p q, K.op (low (high h x x x) p p q q) (id p) (id q) =
    id (L.op (high h x x x) p q)

namespace Identities
variable (s : Identities h j x K)

def cat : Category where
  Obj := Cells.Hom L x x
  Hom p q := Cells.Hom K p q
  one := s.id
  mul := Cells.times K ⟨d+1,j⟩ rfl
  left f := (s.acts _).1 _ f
  right f := (s.acts _).2 _ f
  assoc := fun {p q r t} f g u =>
    K.laws.1 (high j p q r) (high j p r t) (high j q r t) (high j p q t) f g u

def tensor : Tensor s.cat where
  obj p q := L.op (high h x x x) p q
  map := fun {p q r t} => K.op (low (high h x x x) p q r t)
  one := s.paired
  mul := by
    intro p q r t u v f g i l
    let c := high h x x x
    exact K.laws.2 (i := ⟨d,h⟩) (j := ⟨d+1,j⟩) (Nat.lt_succ_self d)
      (high j p q r) (high j t u v) (low c p r t v) (low c p q t u)
      (low c q r u v) (high j _ _ _) f g i l
  assoc := fun p q r =>
    L.laws.1 (high h x x x) (high h x x x) (high h x x x) (high h x x x) p q r
  assoc_map := by
    intro p q r t u v f g i
    let c := high h x x x
    exact assoc_heq K (low c p q r t) (low c _ _ u v) (low c r t u v) (low c p q _ _) f g i

theorem unique (p : Cells.Hom L x x) {f : Cells.Hom K p p}
    (u : Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) f) : f = s.id p :=
  ((s.acts p).2 p f).symm.trans (u.1 p (s.id p))

theorem iso {p q : Cells.Hom L x x}
    (g : Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq) (bd x x) p q) :
    Nonempty (Iso s.cat p q) := by
  obtain ⟨f,r,u,v⟩ := g
  exact ⟨⟨f,r,s.unique _ u,s.unique _ v⟩⟩

end Identities

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
