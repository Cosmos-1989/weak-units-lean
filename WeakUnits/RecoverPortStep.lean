module
public import WeakUnits.IdenticalWiring

@[expose] public section

/-! # Recovering a leading step and deleting it from the wiring -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
variable {q r : List E} {m n : History P} {w : Nat}
variable {u : Option E}

theorem Follow.mem (h : Follow p l i (some a) j) : a ∈ p := by
  generalize e : some a = b at h
  induction h with
  | boundary => cases e
  | enter => cases e; exact List.mem_cons_self
  | pass _ _ ih => exact List.mem_cons_of_mem _ (ih e)

theorem bypass_iff (b : s.bypass i j) :
    Follow (a :: p) (s :: l) i u k ↔ Follow p l j u k := by
  refine ⟨?_,fun h => .pass b h⟩
  intro h
  cases h with
  | enter t => exact False.elim (exclusive t b)
  | pass e t =>
    obtain rfl := Step.bypass_det b e
    exact t

theorem here_iff (h : a ∉ p) (b : i < (P.output s.rule).length) :
    Leads (a :: p) (s :: l) a i u j ↔ Follow p l (s.left.length + i) u j := by
  refine ⟨?_,fun t => .here b t⟩
  intro t
  cases t with
  | here _ w => exact w
  | later w => exact False.elim (h w.mem)

theorem later_iff (h : a ≠ b) :
    Leads (a :: p) (s :: l) b i u j ↔ Leads p l b i u j := by
  refine ⟨?_,fun t => .later t⟩
  intro t
  cases t with
  | here => exact False.elim (h rfl)
  | later w => exact w

theorem Same.tail (h : a ∉ p)
    (t : Same s.src.length (a :: p) (s :: l) (a :: p) (s :: m)) :
    Same s.dst.length p l p m := by
  constructor
  · intro i b u j
    rcases output_preimage s i with ⟨k,w,rfl⟩ | ⟨k,w⟩
    · exact (here_iff h w).symm.trans ((t.outputs a k u j).trans (here_iff h w))
    have v : k < s.src.length := by
      simp only [Step.dst,List.length_append] at b
      simp only [Step.src,List.length_append]
      rcases w with ⟨_,_⟩ | ⟨_,_,_⟩ <;> omega
    exact (bypass_iff w).symm.trans ((t.inputs k v u j).trans (bypass_iff w))
  intro b i u j
  by_cases e : a = b
  · subst b
    exact iff_of_false (fun v => h v.mem) (fun v => h v.mem)
  exact (later_iff e).symm.trans ((t.outputs b i u j).trans (later_iff e))

theorem Same.head {t : Step P} (h : a ∉ p) (e : s.src = t.src) (f : s.rule = t.rule)
    (w : Same s.src.length (a :: p) (s :: l) (a :: p) (t :: m)) : s = t := by
  have k : Follow (a :: p) (s :: l) s.left.length (some a) 0 :=
    .enter ⟨rfl,List.length_pos_iff.mpr (P.positive _)⟩
  have b : s.left.length < s.src.length := by
    have z := List.length_pos_iff.mpr (P.positive s.rule)
    simp only [Step.src,List.length_append]
    omega
  have u := (w.inputs _ b _ _).mp k
  have g : s.left.length = t.left.length := by
    cases u with
    | enter v => exact v.1
    | pass _ v => exact False.elim (h v.mem)
  simp only [Step.src,List.append_assoc,f] at e
  obtain ⟨r,j⟩ := List.append_inj e g
  have z := List.append_cancel_left j
  have eq {s t : Step P} (r : s.left = t.left) (f : s.rule = t.rule) (z : s.right = t.right) :
      s = t := by
    cases s
    cases t
    cases r
    cases f
    cases z
    rfl
  exact eq r f z

end Connections
end WeakUnits.Rewriting
