module
public import WeakUnits.BandComposition
public import WeakUnits.PureThreeTest

@[expose] public section

variable {width : Nat}

/-! # Actions indexed by the actual nonempty words of the free point -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
noncomputable section

namespace Model
variable {d : Nat} {i j : Fin width} {G : Grid} {D : Domain G}
    (E : Free D) {b c f : (vertex d width).Ends} {r s t : (Words d width).Ends}

def acts (E : Free D) (d : Nat) :=
  semigroup (width := width) d (Tiles.Action D (G.src E.p)) Tiles.Action.mul Tiles.Action.assoc

def word {b : (vertex d width).Ends} (w : (Words d width).X b) : Tiles.Action D (G.src E.p) :=
  extension (acts (width := width) E d) (G := fun _ => Unit) (fun _ _ => E.first) b w

theorem word_mul (p : (vertex d width).next.P i b c f) (u : (Words d width).X b) (v : (Words d width).X c) :
    word E ((Words d width).op p u v) = (word E u).mul (word E v) :=
  (free_extension (acts (width := width) E d) (G := fun _ => Unit) (fun _ _ => E.first)).1 p u v

theorem obj_mul (p : (vertex d width).next.P i b c f) (u : (Words d width).X b) (v : (Words d width).X c) :
    (word E ((Words d width).op p u v)).obj = (word E u).obj ⊛ (word E v).obj := by
  rw [word_mul,Tiles.Action.mul_obj]

abbrev Wall (E : Free D) (r : (Words d width).Ends) :=
  {P : Band D (G.src E.p) // P.src = word E r.src ∧ P.tgt = word E r.tgt}

def generate (r : (Words d width).Ends) : Wall E r :=
  ⟨⟨word E r.src,word E r.tgt,E.choose _ _⟩,rfl,rfl⟩

theorem nextTo {x y z : (Words d width).X b} (P : Wall E (bd x y)) (Q : Wall E (bd y z)) :
    P.val.tgt = Q.val.src := P.property.2.trans Q.property.1.symm

def mix (d : Nat) (i : Fin width) (P Q : Band D (G.src E.p)) :=
  if i.val = d then P.tensor Q else P.seq Q

theorem inside (p : (Words d width).next.P i r s t) (P : Wall E r) (Q : Wall E s) :
    (mix E d i P.val Q.val).src = word E t.src ∧ (mix E d i P.val Q.val).tgt = word E t.tgt := by
  cases p with
  | top h =>
    have k := nextTo E P Q
    unfold mix
    rw [ite_eq_right (by omega),Band.seq_src k,Band.seq_tgt k]
    exact ⟨P.property.1,Q.property.2⟩
  | low p u v x y =>
    unfold mix
    rw [ite_eq_left (direction p)]
    change P.val.src.mul Q.val.src = word E ((Words d width).op p u x) ∧
      P.val.tgt.mul Q.val.tgt = word E ((Words d width).op p v y)
    rw [P.property.1,P.property.2,Q.property.1,Q.property.2,word_mul,word_mul]
    exact ⟨rfl,rfl⟩

def glue (p : (Words d width).next.P i r s t) (P : Wall E r) (Q : Wall E s) :
    Wall E t := ⟨mix E d i P.val Q.val,inside E p P Q⟩

end Model
end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
