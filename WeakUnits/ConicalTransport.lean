module
public import WeakUnits.GroupoidKan
public import WeakUnits.JoinTransfer

@[expose] public section

/-! # The cone criterion trivializes every local system and detects connectedness -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {B : Thin} {x y z w : B.Obj} {a b c : D}


theorem extend {K : Space} (h : Conical B) (k : Kan K) (a : Test B K) :
    ∃ f : Test (cone B) K, ∀ {n} (s : Simplex B n), f.run (thenMap s (base B)) = a.run s := by
  let u : Label (rim B) emptyPart K := ⟨fun s _ p => a.run (origin s (p.resolve_right id)),
    fun j _ _ _ => a.nat j _⟩
  obtain ⟨v,e⟩ := h k u
  exact ⟨⟨fun s => v.val s () (.inl fun _ => trivial),fun j s => v.nat j s () _⟩,
    fun s => (e (thenMap s (base B)) () (.inl fun _ => trivial) (.inl fun _ => trivial)).symm⟩

theorem vertices (h : Conical B) (f : B.Obj → D)
    (k : ∀ x y, B.le x y → f x = f y) : ∃ d, ∀ x, f x = d := by
  let a : Test B (Pasting.discrete D).asSpace :=
    ⟨fun {n} s => f (s.app (⟨0,Nat.succ_pos n⟩ : Fin (n+1))),
      fun u s => k _ _ (s.mono (Fin.zero_le _))⟩
  obtain ⟨t,g⟩ := extend h (Pasting.discrete_test D) a
  refine ⟨t.run (constant (ordinal 0) none),fun x => ?_⟩
  let s := pair (B := cone B) (x := some x) (y := none) trivial
  exact (g (constant (ordinal 0) x)).symm.trans
    ((t.nat (vertex (n := 1) 0) s).symm.trans (t.nat (vertex (n := 1) 1) s))

theorem inhabited (h : Conical B) : Nonempty B.Obj := by
  apply Classical.byContradiction
  intro v
  obtain ⟨d,_⟩ := vertices h (D := Empty) (fun x => False.elim (v ⟨x⟩))
    (fun x => False.elim (v ⟨x⟩))
  exact nomatch d

theorem continued (h : Conical B) (F : Family B D) :
    ∃ G : Family (cone B) D, ∀ {n} (s : Simplex B n),
      G.val (thenMap s (base B)) = F.val s := by
  obtain ⟨t,g⟩ := extend h (Links.kan D) ⟨F.val,F.nat⟩
  exact ⟨⟨t.run,t.nat⟩,g⟩
end Covering
end WeakUnits.Join
