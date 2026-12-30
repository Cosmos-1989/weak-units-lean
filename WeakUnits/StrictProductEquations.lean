module
public import WeakUnits.StrictSpanChoices

@[expose] public section

/-! # Equations for products, composition and the pairing of towers -/
namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
/-- Strict maps compose layer by layer. Products and translations
are fixed by their values on the last and successor layers. -/
structure Rules (w : Nat) where
  compose : ∀ {B C D : Type} {d n} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T} {g : FaceMap T R}
    {U : Tower w S n} {V : Tower w T n} {L : Tower w R n},
      Strict f U V → Strict g V L → Strict (f.seq g) U L
  prod : ∀ {B C D : Type} {d n} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} (f : FaceMap R S) (g : FaceMap R T)
    (U : Tower w S n) (V : Tower w T n), Cone f g U V
  mul : ∀ {B D : Type} {d n} {S : Signature B d w} {R : Signature D d w}
    {i : Fin w} {f g k : FaceMap R S} {U : Tower w S n} {V : Tower w R n},
    Operation i f g k → Strict f V U → Strict g V U → Strict k V U

namespace Rules
variable {w : Nat}

/-- These equations check each of the two strict composites on
all levels, including multiplication in the transverse directions. -/
structure Laws (r : Rules w) : Prop where
  seq₀ : ∀ {B C D d} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    {A : Layer S} {L : Layer T} {M : Layer R} {f : FaceMap S T} {g : FaceMap T R}
    (p : Step f A L) (q : Step g L M),
    r.compose (.last p) (.last q) = .last (p.seq q)
  seq₁ : ∀ {B C D d n} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    {A : Layer S} {L : Layer T} {M : Layer R} {f : FaceMap S T} {g : FaceMap T R}
    {U : Tower w A.next n} {V : Tower w L.next n} {W : Tower w M.next n} (h : d < w)
    (p : Step f A L) (q : Step g L M) (u : Strict p.next U V) (v : Strict q.next V W),
    r.compose (.step (h := h) p u) (.step q v) = .step (p.seq q) (r.compose u v)
  prod₀ : ∀ {B C D d} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T),
    r.prod f g (.last A) (.last L) = ⟨.last (pair f g A L),.last (first f g A L),.last (second f g A L)⟩
  prod₁ : ∀ {B C D d n} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    (f : FaceMap R S) (g : FaceMap R T) (h : d < w) (A : Layer S) (L : Layer T)
    (U : Tower w A.next n) (V : Tower w L.next n),
    r.prod f g (.step h A U) (.step h L V) =
      let P := r.prod (first f g A L).next (second f g A L).next U V
      ⟨.step h (pair f g A L) P.obj,.step _ P.fst,.step _ P.snd⟩
  mul₀ : ∀ {B D d} {S : Signature B d w} {R : Signature D d w}
    {A : Layer S} {M : Layer R} {i : Fin w} {f g k : FaceMap R S}
    (o : Operation i f g k) (p : Step f M A) (q : Step g M A),
    r.mul o (.last p) (.last q) = .last (o.pairing p q)
  mul₁ : ∀ {B D d n} {S : Signature B d w} {R : Signature D d w}
    {A : Layer S} {M : Layer R} {i : Fin w} {f g k : FaceMap R S}
    {U : Tower w A.next n} {W : Tower w M.next n} (h : d < w)
    (o : Operation i f g k) (p : Step f M A) (q : Step g M A)
    (u : Strict p.next W U) (v : Strict q.next W U),
    r.mul o (.step (h := h) p u) (.step q v) =
      .step (o.pairing p q) (r.mul (o.next p q) u v)

def standard (w : Nat) : Rules w := ⟨Strict.seq,product,Operation.multiply⟩

theorem laws (w : Nat) : (standard w).Laws := by
  constructor <;> intros <;> rfl

end Rules

end
end WeakUnits.Cells.Native.Tower.Tensor
