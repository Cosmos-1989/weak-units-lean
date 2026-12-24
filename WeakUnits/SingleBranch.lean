module
public import WeakUnits.FocusSplits

@[expose] public section

/-! # Existence of a canonical interior cut for connected words with at most one branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}
    (D : Widths U)

open Band

namespace Focus
open Stage
variable (W : Weight G) (after : Bool)

open Panel

structure Flanked (W : Weight G) (x : Tile G) : Prop where
  first : holds W false x
  last : holds W true x
  step : index W true x = index W false x + 1

theorem atom {w : U.Ends} (g : G w) : Flanked W (Tile.symbol g) :=
  ⟨valid_base _ _,valid_base _ _,rfl⟩

theorem extend_left (p : Vt x y z) (q : W.count x ≠ 0) (e : Flanked W x) : Flanked W z :=
  ⟨(left_part W false p q).mpr e.first,(left_part W true p q).mpr e.last,
    by rw [index_left W true p q,index_left W false p q,e.step]⟩

theorem extend_right (p : Vt x y z) (q : W.count x = 0) (e : Flanked W y) : Flanked W z := by
  have l := (right_part W false p q).mpr e.first
  have r := (right_part W true p q).mpr e.last
  exact ⟨l,r,by rw [index_right W true p q r,index_right W false p q l,e.step,Nat.add_assoc]⟩

theorem interior (h : Flanked W x) (c : 1 < area x) : ∃ b, inside W b x := by
  have u := bound W true h.last
  have v := h.step
  rcases Nat.eq_zero_or_pos (index W false x) with l|l
  · exact ⟨true,h.last,by omega,by omega⟩
  exact ⟨false,h.first,l,by omega⟩

theorem unary_string (h : Seamless x) (u : number D x = 0) : Flanked (Weight.all G) x := by
  revert h u
  refine Tile.induction (F := fun x => Seamless x → number D x = 0 → Flanked (Weight.all G) x)
    (fun g _ _ => atom _ g) (fun p _ _ h => (h p).elim) ?_ x
  intro a b c p l _ h u
  rw [number_add D p] at u
  have k : (Weight.all G).count a ≠ 0 := by rw [Weight.total]; exact Nat.ne_of_gt (area_pos a)
  exact extend_left _ p k (l (FullBand.through_left h p
    (FullBand.of_number (D := D) (by omega))) (by omega))

theorem one_branch (h : Seamless x) (u : number D x = 1) : Flanked (branches D G) x := by
  revert h u
  refine Tile.induction (F := fun x => Seamless x → number D x = 1 → Flanked (branches D G) x)
    (fun g _ _ => atom _ g) (fun p _ _ h => (h p).elim) ?_ x
  intro a b c p l r h u
  rw [number_add D p] at u
  by_cases f : number D a = 0
  · exact extend_right _ p f (r (FullBand.through_right h p (FullBand.of_number f)) (by omega))
  have k : number D b = 0 := by omega
  exact extend_left _ p f (l (FullBand.through_left h p (FullBand.of_number k)) (by omega))

theorem small (h : Seamless x) (u : number D x ≤ 1) (c : 1 < area x) :
    ∃ W b, inside W b x := by
  rcases Nat.eq_zero_or_pos (number D x) with v|v
  · exact ⟨_,interior _ (unary_string D h v) c⟩
  exact ⟨_,interior _ (one_branch D h (by omega)) c⟩

end Focus

end
end WeakUnits.Cells.Plane
