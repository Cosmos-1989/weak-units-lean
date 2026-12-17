module
public import WeakUnits.TamRecEssential

@[expose] public section

/-! # Restriction of recursive equivalences to coproduct summands -/
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y : Space.{u} n}
    {U V : Space.{u} (n+1)} {I : Type v}

def constMap (X : Space.{u} n) (y : Obj Y) : Hom X Y where
  app := fun {p k} _ => Y.res (Op.drop p) (Delta.drop k) y
  nat := by
    intro p q k l b s _
    rw [Y.comp,Op.comp_drop,Delta.comp_drop]

variable {Z W : I → Space.{u} n} (S : Split Z X) (T : Split W Y)

theorem retract (i : I) (z : Obj (Z i)) :
    ∃ g : Hom X (Z i), ∀ {p k} (x : (Z i).pt p k), g.app ((S.inj i).app x) = x := by
  classical
  let r : ∀ j, Hom (Z j) (Z i) :=
    fun j => if e : j = i then e ▸ Hom.id (Z i) else constMap _ z
  have ret : r i = Hom.id _ := by simp [r]
  have cover (p : Shape n) (k : Nat) (x : X.pt p k) :
      ∃ y : (Z i).pt p k, ∀ j (a : (Z j).pt p k), (S.inj j).app a = x → y = (r j).app a := by
    obtain ⟨j,a,rfl⟩ := S.cover x
    refine ⟨(r j).app a,?_⟩
    intro l b e
    cases S.separate _ _ e
    exact congrArg (r _).app (S.mono _ _ _ e).symm
  let g : Hom X (Z i) := {
    app x := Classical.choose (cover _ _ x)
    nat := by
      intro p q k l b s x
      obtain ⟨j,a,rfl⟩ := S.cover x
      rw [Classical.choose_spec (cover _ _ _) j _ ((S.inj j).nat b s a),
        Classical.choose_spec (cover _ _ _) j a rfl,(r j).nat] }
  refine ⟨g,?_⟩
  intro p k x
  exact (Classical.choose_spec (cover _ _ _) i x rfl).trans
    (congrArg (fun t => t.app x) ret)

theorem separated {i j : I} (x : Obj (Z i)) (y : Obj (Z j))
    (h : Eqv X ((S.inj i).app x) ((S.inj j).app y)) : i = j := by
  cases n with
  | zero => exact S.separate _ _ h
  | succ n =>
    have sep {a b : Obj X} (h : Eqv X a b) :
        ∀ {i j : I} (x : Obj (Z i)) (y : Obj (Z j)), (S.inj i).app x = a →
          (S.inj j).app y = b → i = j := by
      change Closure _ _ _ at h
      induction h with
      | step t =>
        obtain ⟨_,_,⟨e,_⟩,_⟩ := t
        obtain ⟨l,c,hc⟩ := S.single _ e
        intro i j x y hx hy
        have u : l = i := S.separate (c 0) x ((congrFun hc 0).trans hx.symm)
        have v : l = j := S.separate (c 1) y ((congrFun hc 1).trans hy.symm)
        exact u.symm.trans v
      | refl => exact fun x y hx hy => S.separate x y (hx.trans hy.symm)
      | sym _ ih => exact fun x y hx hy => (ih y x hy hx).symm
      | @trans a b c _ _ ih jh =>
        obtain ⟨l,z,hz⟩ := S.cover b
        exact fun x y hx hy => (ih x z hx hz).trans (jh z y hz hy)
    exact sep h x y rfl rfl

theorem reflect {i : I} (x y : Obj (Z i))
    (h : Eqv X ((S.inj i).app x) ((S.inj i).app y)) : Eqv (Z i) x y := by
  obtain ⟨g,hg⟩ := retract S i x
  have t := eqv_map g h
  rw [hg,hg] at t
  exact t

theorem fibre_square {Z W : I → Space.{u} (n+1)}
    (S : Split Z U) (T : Split W V)
    (f : ∀ i, Hom (Z i) (W i)) (g : Hom U V)
    (sq : ∀ i {p k} (x : (Z i).pt p k), g.app ((S.inj i).app x) =
      (T.inj i).app ((f i).app x))
    (i : I) (c : Tuple (Z i) 1) :
    DK (fibreNat (f i) c) ↔ DK (fibreNat g (fun t => (S.inj i).app (c t))) := by
  let v : Tuple (W i) 1 := fun t => (f i).app (c t)
  have eq : (fun t => g.app ((S.inj i).app (c t))) =
      (fun t => (T.inj i).app (v t)) := funext fun t => sq _ _
  have changeTarget : ∃ r : Hom (fibre (W i) v)
      (fibre V (fun t => g.app ((S.inj i).app (c t)))), Iso r ∧
      ∀ {p k} (x : (fibre (W i) v).pt p k),
        (r.app x).val = (T.inj i).app x.val := by
    rw [eq]
    exact ⟨_,T.iso_fibre i v,fun _ => rfl⟩
  obtain ⟨r,hr,er⟩ := changeTarget
  apply transport _ (fibreNat (S.inj i) c) r (S.iso_fibre _ _) hr
  intro p k x
  exact Subtype.ext ((sq i x.val).trans (er ((fibreNat (f i) c).app x)).symm)

/-- An equivalence over a discrete index set is exactly a family
of equivalences. In particular no essential image can cross indices. -/
theorem sum_iff (f : ∀ i, Hom (Z i) (W i)) (g : Hom X Y)
    (sq : ∀ i {p k} (x : (Z i).pt p k), g.app ((S.inj i).app x) =
      (T.inj i).app ((f i).app x)) :
    (∀ i, DK (f i)) ↔ DK g := by
  cases n with
  | zero =>
    constructor
    · intro h
      apply sum_coverage S T f _ g sq
      exact h
    · intro h i p k
      constructor
      · intro x y e
        apply S.mono _ _ _
        apply (h p k).1
        rw [sq,sq,e]
      · intro y
        obtain ⟨x,hx⟩ := (h p k).2 ((T.inj i).app y)
        obtain ⟨j,x,rfl⟩ := S.cover x
        rw [sq] at hx
        cases T.separate _ _ hx
        exact ⟨x,T.mono _ _ _ hx⟩
  | succ n =>
    constructor
    · intro hf
      constructor
      · intro y
        obtain ⟨i,y,rfl⟩ := T.cover y
        obtain ⟨x,hx⟩ := (hf i).1 y
        refine ⟨(S.inj i).app x,?_⟩
        rw [sq]
        exact eqv_map (T.inj i) hx
      · intro a
        let b : Tuple Y 1 := fun j => g.app (a j)
        by_cases e : ∃ p k, Nonempty ((fibre Y b).pt p k)
        · obtain ⟨p,k,⟨z⟩⟩ := e
          obtain ⟨i,d,hd⟩ := T.single b z
          have find (t : Fin 2) : ∃ x, (S.inj i).app x = a t := by
            obtain ⟨j,x,hx⟩ := S.cover (a t)
            have h : (T.inj j).app ((f j).app x) = (T.inj i).app (d t) :=
              (sq j x).symm.trans ((congrArg g.app hx).trans (congrFun hd t).symm)
            cases T.separate _ _ h
            exact ⟨x,hx⟩
          obtain ⟨c,hc⟩ := Classical.skolem.mp find
          have e : (fun j => (S.inj i).app (c j)) = a := funext hc
          subst a
          exact (fibre_square S T f g sq i c).mp ((hf i).2 c)
        · exact of_coverage (empty_target _ (fun y => e ⟨_,_,⟨y⟩⟩))
    · intro h i
      refine ⟨?_,fun a => (fibre_square S T f g sq i a).mpr (h.2 _)⟩
      intro y
      obtain ⟨x,hx⟩ := h.1 ((T.inj i).app y)
      obtain ⟨j,x,rfl⟩ := S.cover x
      rw [sq] at hx
      cases separated T _ _ hx
      exact ⟨x,reflect T _ _ hx⟩

theorem segal_iff (g : Globular U) (m : Nat) :
    (∀ a : Tuple U m, DK (segalMap a)) ↔ DK (segal g m) := by
  apply sum_iff (splitLayer g m) (sumSplit _) segalMap
  intro a p k y
  obtain ⟨x,hx⟩ := y
  cases Over.unique hx
  rfl

end WeakUnits.Tamsamani.Recursive.Essential
