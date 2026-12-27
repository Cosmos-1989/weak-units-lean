module
public import WeakUnits.ExtractionFold

@[expose] public section

/-! # The extracted frame and the remainder are invariant under both associations -/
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

theorem same (p : s.Valid a l) (q : s.Valid a m')
    (r : ∀ (_ : s.active a) {u v}, l = some u → m' = some v → s.Good a u → s.Good a v → u = v) :
    l = m' := by
  by_cases h : s.active a
  · obtain ⟨u,e,t⟩ := p.found h
    obtain ⟨v,f,w⟩ := q.found h
    exact e.trans ((congrArg some (r h e f t w)).trans f.symm)
  exact (p.absent h).trans (q.absent h).symm

theorem found (e : s.fold.valid a l) (p : s.active a) : ∃ u, l = some u :=
  let h := Valid.found e p
  ⟨h.choose,h.choose_spec.1⟩

theorem add_left (j : s.fold.Join 0 a b c l m' n') (e : m' = some p) (f : n' = some q) :
    s.Prepend a p q := Rule.second j.rule e f

theorem add_right (j : s.fold.Join 0 a b c l m' n') (e : l = some p) (f : n' = some q) :
    s.Append p b q := Rule.first j.rule e f

theorem add_after (j : s.fold.Join 1 a b c l m' n') (e : l = some p) (f : n' = some q) :
    s.Push b p q := Rule.first j.rule e f

theorem add_before (j : s.fold.Join 1 a b c l m' n') (e : m' = some p) (f : n' = some q) :
    ∃ d, s.Rise a b c p q d := Rule.second j.rule e f

theorem horizontal_assoc (s : Pivot G) : s.fold.Associative 0 := by
  intro x y z a b c l m n i j v w p q r t
  apply same (s := s) q.last t.last
  intro h V W ev ew u f
  rcases (present_sum q.prod).mp h with h|h
  · obtain ⟨_,e⟩ := found p.last h
    rcases (present_sum p.prod).mp h with d|d
    · obtain ⟨_,k⟩ := found p.left d
      exact (Append.compose r.prod (s.right_plain t.prod t.inside d)
        (add_right p k e) (add_right q e ev)).equal (add_right t k ew) u f
    obtain ⟨_,k⟩ := found p.right d
    obtain ⟨_,i⟩ := found r.last (d.up (.left r.prod))
    exact middle (add_left p k e) (add_right q e ev) (add_right r k i) (add_left t i ew) u f
  obtain ⟨_,e⟩ := found r.last (h.up (.right r.prod))
  obtain ⟨_,k⟩ := found q.right h
  exact (add_left q k ev).equal (Prepend.compose p.prod (s.left_plain q.prod q.inside h)
    (add_left r k e) (add_left t e ew)) u f

theorem vertical_assoc (s : Pivot G) : s.fold.Associative 1 := by
  intro x y z a b c l m n i j v w p q r t
  apply same (s := s) q.last t.last
  intro h V W ev ew u f
  rcases (present_sum q.prod).mp h with h|h
  · obtain ⟨_,e⟩ := found p.last h
    rcases (present_sum p.prod).mp h with d|d
    · obtain ⟨_,k⟩ := found p.left d
      exact (Push.compose r.prod (add_after p k e) (add_after q e ev)).equal (add_after t k ew) u f
    obtain ⟨_,k⟩ := found p.right d
    obtain ⟨_,i⟩ := found r.last (d.up (.left r.prod))
    obtain ⟨_,p'⟩ := add_before p k e
    obtain ⟨_,t'⟩ := add_before t i ew
    exact (p'.push p.prod r.prod q.prod q.inside d (add_after q e ev)
      (add_after r k i)).equal t' u f
  obtain ⟨_,e⟩ := found r.last (h.up (.right r.prod))
  obtain ⟨_,k⟩ := found q.right h
  obtain ⟨_,q'⟩ := add_before q k ev
  obtain ⟨_,r'⟩ := add_before r k e
  obtain ⟨_,t'⟩ := add_before t e ew
  obtain ⟨_,_,c'⟩ := Rise.compose p.prod t' r'
  exact q'.equal c' u f

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
