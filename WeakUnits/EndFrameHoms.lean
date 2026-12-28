module
public import WeakUnits.BandReadingLaws

@[expose] public section

variable {width : Nat}

/-! # Ordinary hom categories on the top layer of the three-dimensional model -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {Y : Layer K.next} {l : d+2 < width}

variable {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : LayerTest (n := 2) F v.products)

open WeakUnits.Tiles (Frame Bifunctor FullOn)
namespace EndFrame
variable {p q r s t z : Cells.Hom L x x}

def category (p q : Cells.Hom L x x) : Category where
  Obj := Cells.Hom K p q
  Hom b c := Cells.Hom Y b c
  one := u.unit
  mul := Cells.times Y ⟨d+2,l⟩ rfl
  left := by
    intro a b f
    have z := u.unit_acts a
    unfold IsIdentity at z
    rw [ground_eq] at z
    exact z.1 b f
  right := by
    intro a b f
    have z := u.unit_acts b
    unfold IsIdentity at z
    rw [ground_eq] at z
    exact z.2 a f
  assoc := fun {a b c d} f g i =>
    Y.laws.1 (high l a b c) (high l a c d) (high l b c d) (high l a b d) f g i

theorem id_acts (b : Cells.Hom K p q) : Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) (u.unit b) := by
  have z := u.unit_acts b
  unfold IsIdentity at z
  rw [ground_eq] at z
  exact z

theorem is_id {b : Cells.Hom K p q} {f : Cells.Hom Y b b}
    (z : Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) f) : f = u.unit b :=
  ((id_acts u b).2 _ f).symm.trans (z.1 _ _)

theorem iso_iff (b c : Cells.Hom K p q) :
    Adjacent Y ⟨d+2,l⟩ rfl (fun _ => Eq) (bd p q) b c ↔
    Nonempty (Iso (category u p q) b c) := by
  constructor
  · rintro ⟨f,g,l,r⟩
    exact ⟨⟨f,g,is_id u l,is_id u r⟩⟩
  rintro ⟨f⟩
  exact ⟨f.to,f.inv,(congrArg (fun t : Cells.Hom Y b b =>
      Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) t) f.unit).mpr (id_acts u b),
    (congrArg (fun t : Cells.Hom Y c c =>
      Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) t) f.counit).mpr (id_acts u c)⟩

include v in
theorem vert_pair (a₁ : Cells.Hom K p q) (b : Cells.Hom K q r) :
    Y.op (low (high j p q r) a₁ a₁ b b) (u.unit a₁) (u.unit b) =
      u.unit (K.op (high j p q r) a₁ b) := by
  have h := v.closed (bd x x) (0 : Fin 1) _ _
    ((marked_identity u.marks a₁ _).mpr (u.unit_acts a₁))
    ((marked_identity u.marks b _).mpr (u.unit_acts b))
  have s := (marked_identity u.marks (K.op (high j p q r) a₁ b) _).mp
    ((congrArg ((down (down F) (bd p r)).has (0 : Fin 1))
      (String.bead_mul (N := Native.constant Y (site 0)) (x := (theta 0).pt)
        (high j p q r) (u.unit a₁) (u.unit b))).mp h)
  unfold IsIdentity at s
  rw [ground_eq] at s
  exact is_id u s

end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
