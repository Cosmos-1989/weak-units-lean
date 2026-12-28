module
public import WeakUnits.SlotExpressions

@[expose] public section

/-! # The embeddings for slot restrictions agree with the syntactic occurrence maps -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

namespace Expression

theorem read_tag (p : Expression b₀ S m X) (i : I) (u : S i) (x : Event (b₀ i)) :
    index X (p.tag i u x) = p.regions.name i u x := by
  classical
  induction p with
  | idle => exact False.elim u
  | slot i =>
    cases u
    rw [index_rename]
    rfl
  | @pair S T X Y m l d p q e dis f g =>
    let F := Classical.choice (pair_space (d := d) (a := X.arrow) (b := Y.arrow) e)
    rw [index_join X Y e F]
    change F.name (Sum.map (index X) (index Y)
      (if k : S i then Sum.inl (p.tag i k x) else Sum.inr (q.tag i (u.resolve_left k) x))) =
      if k : S i then F.name (.inl (p.regions.name i k x))
        else F.name (.inr (q.regions.name i (u.resolve_left k) x))
    by_cases k : S i
    · rw [dite_eq_left k,dite_eq_left k]
      exact congrArg (fun z => F.name (.inl z)) (f k)
    rw [dite_eq_right k,dite_eq_right k]
    exact congrArg (fun z => F.name (.inr z)) (g (u.resolve_left k))

theorem agrees (p : Expression b₀ S m X) (w : X.arrow = a)
    (L : (spaceBook Z).Regions a b₀ S m) (i : I) (u : S i) :
    indexAt X a w ∘ p.tag i u = L.name i u := by
  subst a
  exact (funext (p.read_tag i u)).trans (p.regions.unique L i u)

/-- Any change of syntactic presentation respects all the slot embeddings. -/
theorem retained {f : X.Event → Y.Event} (p : Expression b₀ S m X)
    (q : Expression b₀ S m Y) (h : Change X Y f) (i : I) (u : S i) :
    f ∘ p.tag i u = q.tag i u := by
  classical
  obtain ⟨⟨g,_,v,_⟩,_⟩ := index_order Y
  have z := p.agrees h.sound.1 q.regions i u
  rw [natural h rfl] at z
  funext x
  exact (v _).symm.trans ((congrArg g ((congrFun z x).trans
    (q.read_tag i u x).symm)).trans (v _))

end Expression

end Register
end
end WeakUnits.Rewriting.Marked
