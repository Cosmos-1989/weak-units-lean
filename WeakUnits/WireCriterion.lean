module
public import WeakUnits.BlockIdentity

@[expose] public section

/-! # A scheduling criterion in terms of ports alone -/
namespace WeakUnits.Rewriting.Partition
open Orders

variable {P : Rules} {E B : Type} {d : E → Tile P} {p : List E}

def arrow (U : Partition d p B) (b c : B) : Prop :=
  b ≠ c ∧ ∃ x y, U.owner x = b ∧ U.owner y = c ∧ Planar.sliceWire (slice d p) x y

def consecutive (U : Partition d p B) : Prop :=
  ∃ q : List B, q.Nodup ∧ (∀ b, b ∈ q) ∧
    Route (overlap d) p (q.flatMap (fun b => (U.part b).code))

theorem schedules (U : Partition d p B) {x y : Line P.Edge} {l : History P}
    (h : Plot d x p l y) :
    (U.consecutive ↔ ∀ b, ¬ Relation.TransGen U.arrow b b) ∧
    (U.consecutive ↔ ∀ a b, a ≠ b → Together p (U.part a) (U.part b)) := by
  have e : U.consecutive ↔ ∃ s, U.Context x y s := by
    constructor
    · rintro ⟨q,nd,f,r⟩
      obtain ⟨_,g,_⟩ := h.permute r
      obtain ⟨s,k,_⟩ := Macro.contract U.part (q := q) g
      exact ⟨s,q,nd,f,k,r⟩
    rintro ⟨_,q,nd,f,_,r⟩
    exact ⟨q,nd,f,r⟩
  rw [e]
  exact ⟨U.collapse h,⟨fun ⟨_,c⟩ => Context.pairs U c,fun a => U.realize h (U.orderable a)⟩⟩

end WeakUnits.Rewriting.Partition
