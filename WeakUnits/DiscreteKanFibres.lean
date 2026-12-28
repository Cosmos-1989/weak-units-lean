module
public import WeakUnits.TruncatedEquivalence
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Assembling Kan fibres over a discrete space, including empty fibres -/

namespace WeakUnits.Pasting
open Classical
noncomputable section
variable {D : Type} {X Y : Simp} {m n : Nat}
namespace Map
variable (p : Map X (discrete D))

/-- Only inhabited fibres need a choice of a fallback vertex. -/
abbrev Used := {d : D // Nonempty ((p.fibre d).obj 0)}

def label : Map X (discrete p.Used) where
  app x := ⟨p.app x,⟨⟨X.act (Arrow.pick 0) x,p.natural _ _⟩⟩⟩
  natural f x := Subtype.ext (p.natural f x)

def projectTo (d : p.Used) : Map X (p.fibre d.val) where
  app {n} x := if h : (p.app x : D) = d.val then ⟨x,h⟩
    else (p.fibre d.val).constant (choice d.property) n
  natural f x := by
    by_cases h : (p.app x : D) = d.val
    · have e : (p.app (X.act f x) : D) = d.val := (p.natural f x).trans h
      erw [dite_eq_left e,dite_eq_left h]
      rfl
    have t : (p.app (X.act f x) : D) ≠ d.val := fun e => h ((p.natural f x).symm.trans e)
    erw [dite_eq_right t,dite_eq_right h]
    exact ((p.fibre d.val).constant_natural _ _).symm

theorem restrict_project (d : p.Used) (x : X.obj n) (h : p.app x = d.val) :
    ((p.projectTo d).app x).val = x := by
  change (if g : (p.app x : D) = d.val then (⟨x,g⟩ : (p.fibre d.val).obj n) else _).val = x
  erw [dite_eq_left h]

theorem kan_of_fibres (k : ∀ d, KanObject (p.fibre d)) : KanObject X := by
  intro T U V i w a
  obtain ⟨b,r⟩ := discrete_kan p.Used i w (a.post p.label)
  have l (d : p.Used) := k d.val i w (a.post (p.projectTo d))
  let s (d : p.Used) := (l d).choose.post (p.embed d.val)
  let u : PartialMap V X := {
    val := fun t h => (s (b.val t h)).val t h
    natural := fun f t h => by
      change (s _).val _ _ = _
      rw [b.natural]
      exact (s (b.val t h)).natural f t h }
  refine ⟨u,PartialMap.ext fun t h => ?_⟩
  let d := b.val t (i t h)
  have v : p.app (a.val t h) = d.val := congrArg Subtype.val (val_eq r t h).symm
  exact (congrArg Subtype.val (val_eq (l d).choose_spec t h)).trans
    (p.restrict_project d (a.val t h) v)

end Map
end
end WeakUnits.Pasting
