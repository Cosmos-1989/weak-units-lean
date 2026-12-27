module
public import WeakUnits.ExtractionAssociativity

@[expose] public section

/-! # Descent of a branch extraction to the actual free planar word -/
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

variable {s : Pivot G} {p q r t u₁ u₂ w₁ w₂ p₁ p₂ q₁ q₂ r₁ r₂ : Display G}
open Adjoin

variable {axis : Fin 4} {l m' n' o : Option (Display G)}

theorem exchange (s : Pivot G) : s.fold.Interchange := by
  intro x y z w a b c t v i j k l m n o r f g p q h u e d
  apply same (s := s) h.last d.last
  intro t W V ef eg y' z'
  rcases (present_sum h.prod).mp t with a'|b'
  · obtain ⟨_,em⟩ := found p.last a'
    have left := add_right h em ef
    rcases (present_sum p.prod).mp a' with x'|x'
    · obtain ⟨_,ei⟩ := found p.left x'
      obtain ⟨_,eo⟩ := found u.last (x'.up (.left u.prod))
      exact left.equal (Push.append q.prod e.prod (s.right_plain h.prod h.inside a')
        (add_after p ei em) (add_right u ei eo) (add_after d eo eg)) y' z'
    obtain ⟨_,ej⟩ := found p.right x'
    obtain ⟨_,er⟩ := found e.last (x'.up (.left e.prod))
    obtain ⟨_,a⟩ := add_before p ej em
    obtain ⟨_,b⟩ := add_before d er eg
    exact left.equal (Rise.append q.prod p.prod h.prod u.prod e.prod d.prod h.inside
      x' a (add_right e ej er) b) y' z'
  obtain ⟨_,en⟩ := found q.last b'
  have right := add_left h en ef
  rcases (present_sum q.prod).mp b' with x'|x'
  · obtain ⟨_,ek⟩ := found q.left x'
    obtain ⟨_,eo⟩ := found u.last (x'.up (.right u.prod))
    exact right.equal (Push.prepend p.prod e.prod (s.left_plain h.prod h.inside b')
      (add_after q ek en) (add_left u ek eo) (add_after d eo eg)) y' z'
  obtain ⟨_,el⟩ := found q.right x'
  obtain ⟨_,er⟩ := found e.last (x'.up (.right e.prod))
  obtain ⟨_,a⟩ := add_before q el en
  obtain ⟨_,b⟩ := add_before d er eg
  exact right.equal (Rise.prepend p.prod q.prod h.prod u.prod e.prod d.prod h.inside
    x' a (add_left e el er) b) y' z'

theorem coherent (s : Pivot G) : s.fold.Coherent :=
  ⟨s.horizontal_assoc,s.vertical_assoc,s.exchange⟩

def extract (s : Pivot G) (x : Tile G) : Option (Display G) := s.fold.evaluate x

theorem correct (p : Subword x s.word) : s.Valid x (s.extract x) :=
  PlanarFold.ok (F := s.fold) p

theorem occurrence (p : Subword x s.word) (k : s.active x) :
    ∃ u, s.extract x = some u ∧ s.Good x u :=
  (correct p).found k

theorem extracted (p : Subword x s.word) (h : s.extract x = some q) : s.Good x q := by
  have r := correct p
  by_cases t : s.active x
  · obtain ⟨_,w,u⟩ := r.found t
    cases Option.some.inj (w.symm.trans h)
    exact u
  rw [r.absent t] at h
  contradiction

theorem transport (e : Vt a b c) (h : Subword c s.word) (g : s.extract a = some p)
    (i : s.extract c = some q) : s.Push b p q :=
  add_after (PlanarFold.on_product s.coherent e h) g i

theorem displacement (e : Vt a b c) (h : Subword c s.word) (g : s.extract b = some p)
    (i : s.extract c = some q) : ∃ d, s.Rise a b c p q d :=
  add_before (PlanarFold.on_product s.coherent e h) g i

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
