module
public import Geometry.OccurrencePoset

@[expose] public section

/-! # Linear extensions as order-preserving bijections to the finite ordinal -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}

abbrev Extension (K : Book M) (a : C) :=
  {f : Events K a ≃ Fin (K.top.count a) // Monotone f}

abbrev Schedule (K : Book M) (a : C) :=
  {l : List (K.E a) // (K.D a).base.Perm l ∧ Orders.Extends (K.R a) l}

abbrev word (f : Events K a ≃ Fin (K.top.count a)) :=
  List.ofFn ((names K a) ∘ f.symm)

theorem word_perm (f : Events K a ≃ Fin (K.top.count a)) :
    (K.D a).base.Perm (word f) := by
  have h := (names K a).injective.comp f.symm.injective
  refine (List.perm_ext_iff_of_nodup (K.D a).nodup (List.nodup_ofFn.mpr h)).mpr fun x => ?_
  exact ⟨fun _ => List.mem_ofFn.mpr ⟨f ((names K a).symm x),by simp⟩,fun _ => (K.D a).all x⟩

theorem ordered (f : Events K a ≃ Fin (K.top.count a)) :
    Orders.Extends (K.R a) (word f) ↔ Monotone f := by
  unfold Orders.Extends word
  rw [List.pairwise_ofFn]
  constructor
  · intro e x y h
    apply le_of_not_gt
    intro v
    have k : ¬ f.symm (f x) < f.symm (f y) := e v
    rw [f.symm_apply_apply,f.symm_apply_apply] at k
    exact k (lt_of_le_of_ne h (fun d => (ne_of_gt v) (congrArg f d)))
  intro l i j h v
  have b := l (le_of_lt (show f.symm j < f.symm i from v))
  rw [f.apply_symm_apply,f.apply_symm_apply] at b
  exact (not_le_of_gt h) b

def listing (p : Extension K a) : Schedule K a :=
  ⟨word p.val,word_perm _,(ordered _).mpr p.property⟩

theorem listing_inj : Function.Injective (listing (K := K) (a := a)) := by
  intro p q h
  have k := List.ofFn_injective (congrArg Subtype.val h :
    List.ofFn ((names K a) ∘ p.val.symm) = List.ofFn ((names K a) ∘ q.val.symm))
  apply Subtype.ext
  have u : p.val.symm = q.val.symm :=
    Equiv.ext fun x => (names K a).injective (congrFun k x)
  exact congrArg Equiv.symm u

theorem enumerate {V : Type} (l : List V) (h : l.Nodup) (w : ∀ x, x ∈ l)
    {n : ℕ} (k : l.length = n) : ∃ e : Fin n ≃ V, List.ofFn e = l := by
  subst n
  have b : Function.Bijective l.get :=
    ⟨List.nodup_iff_injective_get.mp h,fun x => List.get_of_mem (w x)⟩
  exact ⟨Equiv.ofBijective _ b,List.ofFn_get l⟩

theorem listing_onto : Function.Surjective (listing (K := K) (a := a)) := by
  rintro ⟨l,b,c⟩
  have h := b.length_eq.symm.trans (Cutting.size K.top (K.D a))
  obtain ⟨e,v⟩ := enumerate l (b.nodup (K.D a).nodup) (fun i => b.mem_iff.mp ((K.D a).all i)) h
  let f := (names K a).trans e.symm
  have u : word f = l := by
    refine Eq.trans (congrArg List.ofFn ?_) v
    funext i
    exact (names K a).apply_symm_apply (e i)
  exact ⟨⟨f,(ordered f).mp (u.symm ▸ c)⟩,Subtype.ext u⟩

def schedules (K : Book M) (a : C) : Extension K a ≃ Schedule K a :=
  Equiv.ofBijective listing ⟨listing_inj,listing_onto⟩

end
end WeakUnits.Geometry.Occurrence
