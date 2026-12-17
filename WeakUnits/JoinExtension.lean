module
public import WeakUnits.JoinCylinder

@[expose] public section

/-!
# Relative extension on the mapping cylinder

The comparison with the join is a composite of a simplicial inclusion
and a deformation retraction. For the inclusion we prove the full
relative extension property against any parameter monomorphism and
every target lifting simplicial homotopies from either endpoint.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
variable {A B C : Thin} {X K : Space} {V : Part X}

structure FiniteOrder (B : Thin) : Prop where
  antisymm : ∀ x y, B.le x y → B.le y x → x = y
  finite : ∃ l : List B.Obj, ∀ x, x ∈ l

namespace Diagram
open Pt
variable (D : Diagram A B)

/-- The newly added simplices all meet the new ceiling. -/
theorem cover (S : B.Obj → Prop) (b : B.Obj) (l : ∀ c, S c → ¬ B.le c b)
    {n} (s : Simplex D.cylinder n)
    (h : All (D.old (fun c => c = b ∨ S c)) s) :
    All (D.old S) s ∨ All (D.star S b) s := by
  classical
  by_cases off : All (D.old S) s
  · exact .inl off
  refine .inr ?_
  obtain ⟨i,hi⟩ := Classical.not_forall.mp off
  have eq : s.app i = cap b := by
    have y := h i
    cases e : (s.app i : D.Pt) with
    | root => rw [e] at hi; exact (hi trivial).elim
    | slot => rw [e] at hi; exact (hi trivial).elim
    | cap c =>
      rw [e] at hi y
      have t : c = b := y.resolve_right hi
      rw [t]
  intro j
  have cmp : D.related (s.app j) (cap b) ∨ D.related (cap b) (s.app j) := by
    rw [← eq]
    exact (Fin.le_total (n := n+1) j i).imp (fun e => s.mono e) (fun e => s.mono e)
  have y := h j
  cases e : (s.app j : D.Pt) with
  | root => exact trivial
  | slot c x =>
    rw [e] at cmp
    exact cmp.resolve_right id
  | cap c =>
    rw [e] at cmp y
    refine ⟨?_,y⟩
    cases cmp with
    | inr r => exact r
    | inl r =>
      have t : c = b := y.resolve_right (fun k => l c k r)
      rw [t]; exact B.refl _

theorem insert_cap (S : B.Obj → Prop) (b : B.Obj) (law : ∀ c, S c → ¬ B.le c b)
    (kan : Kan K) (a : Label (D.old S) V K) :
    ∃ f : Label (D.old (fun c => c = b ∨ S c)) V K, Contains a f := by
  apply patch a (D.cover S b law)
  let r : Label (D.keep S b) V K := restrict a (D.star S b)
  have t := Runs.land r (D.down S b law) (D.lands S b law)
  have u := (Runs.step kan r (D.down_floor S b law) (fun p _ => D.lands S b law p)
    (D.keep_floor S b)).mp t
  have v := (Runs.step kan r (D.floor_rise S b) (D.keep_floor S b) (D.keep_rise S b)).mp u
  exact (Runs.step kan r (D.rising S b) (fun _ h => h) (D.keep_rise S b)).mpr v

theorem insert_list (kan : Kan K) (a : Label (D.old (fun _ => False)) V K)
    (bs : List B.Obj) (order : bs.Pairwise (fun b c => ¬(B.le c b ∧ c ≠ b))) :
    ∃ f : Label (D.old (fun c => c ∈ bs)) V K, Contains a f := by
  induction bs with
  | nil =>
    have eq : (fun c : B.Obj => c ∈ ([] : List B.Obj)) = (fun _ => False) := by simp
    rw [eq]
    exact ⟨a,fun _ _ _ _ => rfl⟩
  | cons b l ih =>
    obtain ⟨n,ord⟩ := List.pairwise_cons.mp order
    obtain ⟨f,h⟩ := ih ord
    by_cases dup : b ∈ l
    · have eq : (fun c => c ∈ b::l) = (fun c => c ∈ l) := by
        funext c
        exact propext ⟨fun e => (List.mem_cons.mp e).elim (fun k => k ▸ dup) id, List.mem_cons.mpr ∘ Or.inr⟩
      rw [eq]
      exact ⟨f,h⟩
    · have law : ∀ c, c ∈ l → ¬ B.le c b :=
        fun c hc e => n c hc ⟨e,fun d => dup (d ▸ hc)⟩
      obtain ⟨g,k⟩ := D.insert_cap _ b law kan f
      have eq : (fun c => c ∈ b::l) = (fun c => c = b ∨ c ∈ l) :=
        funext fun _ => propext List.mem_cons
      rw [eq]
      refine ⟨g,?_⟩
      intro j s x p q
      have u : Domain (D.old (fun c => c ∈ l)) V s x := by
        refine p.imp (fun d i => ?_) id
        have t := d i
        cases e : (s.app i : D.Pt) <;> rw [e] at t <;> first | exact True.intro | exact False.elim t
      exact (h _ _ p u).trans (k _ _ u q)

/-- Lift maps on the old part against arbitrary parameter inclusions.
The nonexceptional base is finite, but the initial and other fibres
may be infinite. -/
theorem extend (ord : FiniteOrder B) (kan : Kan K)
    (a : Label (D.old (fun _ => False)) V K) :
    ∃ f : Label (total D.cylinder) V K, Contains a f := by
  obtain ⟨l,full⟩ := ord.finite
  let lt (x y : B.Obj) := B.le x y ∧ x ≠ y
  have irr : ∀ x, ¬ lt x x := fun _ h => h.2 rfl
  have tr : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z ⟨u,v⟩ ⟨w,_⟩
    exact ⟨B.trans u w,fun e => v (ord.antisymm x y u (e ▸ w))⟩
  obtain ⟨t,covered,order⟩ := Subdivision.extension lt irr tr l full
  have h := D.insert_list kan a t order
  have eq : D.old (fun c => c ∈ t) = total D.cylinder := by
    funext p
    apply propext
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    cases p with
    | cap => exact covered _
    | _ => exact True.intro
  rw [eq] at h
  exact h

end Diagram
end WeakUnits.Join
