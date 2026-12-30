module
public import WeakUnits.NoRouteAcrossSeam

@[expose] public section

/-! # Every change of component along the inputs is a unique horizontal split -/
namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}

def AtSeam (D : Widths U) (x : Tile G) (k : Nat) :=
  ∃ a b, H a b x ∧ D.len a.src = k

variable {i j k : Nat}

theorem detects_split (d : Draw D x (roots D x) m P) {χ : Name → Prop}
    (e : ∀ ⦃a b⦄, P a b → χ a = χ b) (g : Break χ (roots D x) k) : AtSeam D x k := by
  rw [d.recovers] at e
  obtain ⟨_,h⟩ := Flow.top D x
  obtain ⟨u,v,t,f,_⟩ := h.follows (χ := χ) e g
  have l := (erase G).products t
  rw [forget] at l
  exact ⟨_,_,l,f⟩

theorem input_paths (d : Draw D x (roots D x) m P) (p : i ≤ j) (q : j < D.len x.src) :
    Nonempty (Obstruction.Route P (atWire (roots D x) i) (atWire (roots D x) j)) ↔
      ∀ k, i < k → k ≤ j → ¬ AtSeam D x k := by
  constructor
  · rintro h k s t ⟨u,v,b,rfl⟩
    exact no_crossing d b s t q h
  intro h
  let L := roots D x
  let χ := fun a => Nonempty (Obstruction.Route P (atWire L i) a)
  have f : ∀ ⦃a b⦄, P a b → χ a = χ b := fun _ _ e =>
    propext ⟨fun ⟨g⟩ => ⟨.next g e⟩,fun ⟨g⟩ => ⟨.prev g e⟩⟩
  change χ (atWire L j)
  have b : j < L.length := by rwa [show L.length = D.len x.src from size _ _]
  clear q
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero p
    exact ⟨.start⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le p with rfl|s
    · exact ⟨.start⟩
    have y := ih (by omega) (fun k a c => h k a (by omega)) (by omega)
    have t : χ (atWire L j) = χ (atWire L (j+1)) :=
      Classical.byContradiction fun u =>
        h _ s (Nat.le_refl _) (detects_split d f ⟨Nat.zero_lt_succ _,b,u⟩)
    exact t.mp y

theorem one_cut (d : Draw D x (roots D x) m P) (a : 0 < k) (b : k < D.len x.src) :
    (¬ Nonempty (Obstruction.Route P (atWire (roots D x) (k-1)) (atWire (roots D x) k))) ↔
    ∃ u v, H u v x ∧ D.len u.src = k ∧
      ∀ u' v', H u' v' x → D.len u'.src = k → u' = u ∧ v' = v := by
  constructor
  · intro h
    have e : AtSeam D x k := by
      apply Classical.byContradiction
      intro g
      exact h ((input_paths d (by omega) b).mpr (fun j l r => by rwa [show j = k by omega]))
    obtain ⟨u,v,t,e⟩ := e
    exact ⟨u,v,t,e,fun _ _ s f => Seam.rigid D x s t (f.trans e.symm)⟩
  rintro ⟨u,v,t,rfl,_⟩
  exact no_crossing d t (by omega) (Nat.le_refl _) b

end WeakUnits.Cells.Plane.Ports
