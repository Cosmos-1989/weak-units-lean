module
public import WeakUnits.DiscreteFibre

@[expose] public section

/-! # Assembling the component lifting property over a discrete base -/
namespace WeakUnits.Pasting
variable {X Y Z : Simp} {D : Type} {m n : Nat} {U V : Sub Z}

def PartialMap.constant (d : D) (V : Sub Z) : PartialMap V (discrete D) :=
  ⟨fun _ _ => d,fun _ _ _ => rfl⟩

theorem PartialMap.index_eq {b : PartialMap V (discrete D)}
    (s : ∀ d : D, PartialMap (b.slice d) X)
    {d e : D} (h : d = e) (t : Z.obj n) (k l) : (s d).val t k = (s e).val t l := by
  cases h
  rfl

theorem TrivialFibration.by_constant (p : Map X (discrete D))
    (k : ∀ {Z : Simp} {U V : Sub Z} (i : Below U V) (a : PartialMap U X) (d : D),
      (∀ {n} (t : Z.obj n) g, p.app (a.val t g) = d) →
      ∃ c : PartialMap V X, c.restr i = a ∧ ∀ {n} (t : Z.obj n) g, p.app (c.val t g) = d) :
    TrivialFibration p := by
  intro Z U V i a b e
  let l (d) : PartialMap ((b.restr i).slice d) X :=
    { val := fun t g => a.val t g.choose
      natural := fun u t g => a.natural u t g.choose }
  have each (d : D) := k (b.inSlice d i) (l d) d
    (fun t g => (congrArg (fun w => PartialMap.val w t g.choose) e).trans g.choose_spec)
  let s (d) := (each d).choose
  let w : PartialMap V X :=
    { val := fun t g => (s (b.val t g)).val t ⟨g,rfl⟩
      natural := fun u t g =>
        (PartialMap.index_eq (b := b) s (b.natural u t g) _ _ _).trans
          ((s (b.val t g)).natural u t ⟨g,rfl⟩) }
  exact ⟨w,PartialMap.ext fun t g => congrArg
      (fun w => PartialMap.val w t (show ((b.restr i).slice (b.val t (i t g))).has t from ⟨g,rfl⟩))
      (each _).choose_spec.1,PartialMap.ext fun t g =>
    (each _).choose_spec.2 t ⟨g,rfl⟩⟩

theorem Map.truncated_of_fibres (p : Map X (discrete D))
    (h : ∀ d, Truncated (p.fibre d)) : Truncated X := by
  apply TrivialFibration.by_constant X.quotient
  intro Z U V i a c e
  let d := p.descend c
  obtain ⟨b,r⟩ := p.embed_onto d c rfl
  have over {n} (t : Z.obj n) (k : U.has t) : p.app (a.val t k) = d :=
    (p.descend_eq _).symm.trans (congrArg p.descend (e t k))
  let u : PartialMap U (p.fibre d) :=
    { val := fun t k => ⟨a.val t k,over t k⟩
      natural := fun f t k => Subtype.ext (a.natural f t k) }
  have square : u.post (p.fibre d).quotient = (PartialMap.constant b V).restr i := by
    apply PartialMap.ext
    intro n t k
    exact p.embed_inj d (((p.embed d).quotient_natural (u.val t k)).symm.trans ((e t k).trans r.symm))
  obtain ⟨w,l,g⟩ := h d i u _ square
  refine ⟨w.post (p.embed d),congrArg (fun s => PartialMap.post s (p.embed d)) l,?_⟩
  intro n t k
  exact ((p.embed d).quotient_natural (w.val t k)).trans
    ((congrArg (p.embed d).components (congrArg (fun v => PartialMap.val v t k) g)).trans r)

end WeakUnits.Pasting
