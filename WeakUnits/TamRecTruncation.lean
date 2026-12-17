module
public import WeakUnits.TamRecClasses

@[expose] public section

/-!
# The ordinary truncation of a Tamsamani diagram

The category has the given objects and the equivalence classes of each
hom. Its laws follow from degeneracies and tetrahedra. The inverse
triangle relation is exactly isomorphism in this category.
-/
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer WeakUnits
universe u
variable {n m : Nat} {U V : Space.{u} (n+1)} {x y z w : Obj U}

theorem pull_eq (d e : Delta 1 m) (t : Cell U m) (h : ∀ i, d.app i = e.app i) :
    label U (pull U d t) = label U (pull U e t) :=
  congrArg (fun a => label U (pull U a t)) (Delta.ext h)

theorem mul_restrict (ih : Reflected.{u} n) (h : T U) (f : Arrow U x y) (g : Arrow U y z)
    (t : Cell U m) (d : Delta 2 m) (a b c : Delta 1 m)
    (ha : ∀ i, ((spineEdge 0).comp d).app i = a.app i)
    (hb : ∀ i, ((spineEdge 1).comp d).app i = b.app i)
    (hc : ∀ i, (diag.comp d).app i = c.app i)
    (u : label U (pull U a t) = f.val)
    (v : label U (pull U b t) = g.val) :
    label U (pull U c t) = (multiply h f g).val := by
  have e := mul_face ih h f g (pull U d t)
  rw [pull_comp,pull_comp,pull_comp,Delta.ext ha,Delta.ext hb,Delta.ext hc] at e
  exact e u v

def identity (_h : T U) (x : Obj U) : Arrow U x x :=
  ⟨label U (pull U (Delta.drop 1) x), by
    let a : Tuple U 0 := fun _ => x
    have u : Over U a x := by
      intro i
      have e : Delta.point i = Delta.ident 0 := Delta.ext fun _ => by omega
      rw [e,← Op.to_zero (Op.ident (zero n)),← Delta.to_zero (Delta.ident 0)]
    have v : a ∘ (Delta.drop 1).app = pair U x x := pair_ext rfl rfl
    have t := pull_over u (Delta.drop 1)
    rw [v] at t
    exact ⟨⟨_,t⟩,rfl⟩⟩

def leftDeg : Delta 2 1 := ⟨fun i => if i.val = 2 then 1 else 0,by decide⟩
def rightDeg : Delta 2 1 := ⟨fun i => if i.val = 0 then 0 else 1,by decide⟩

theorem deg (f : Arrow U x y) (s : Obj (fibre U (pair U x y)))
    (_e : label U s.val = f.val) (i : Fin 2) :
    pull U ((Delta.drop 1).comp (Delta.point i)) s.val =
      pull U (Delta.drop 1) (pair U x y i) := by
  have a := s.property i
  rw [← Op.to_zero (Op.ident (zero n)),← Delta.to_zero (Delta.ident 0)] at a
  have b : pull U (Delta.point i) s.val = pair U x y i := a.trans (U.ident _)
  rw [← pull_comp,b]

theorem left_id (ih : Reflected.{u} n) (h : T U) (f : Arrow U x y) :
    multiply h (identity h x) f = f := by
  obtain ⟨s,hs⟩ := f.property
  apply Subtype.ext
  refine Eq.trans ?_ hs
  have a := mul_restrict ih h (identity h x) f s.val leftDeg
    ((Delta.drop 1).comp (Delta.point 0)) (Delta.ident 1) (Delta.ident 1)
    (by decide) (by decide) (by decide)
  rw [deg f s hs 0,pull_id] at a
  exact (a rfl hs).symm

theorem right_id (ih : Reflected.{u} n) (h : T U) (f : Arrow U x y) :
    multiply h f (identity h y) = f := by
  obtain ⟨s,hs⟩ := f.property
  apply Subtype.ext
  refine Eq.trans ?_ hs
  have a := mul_restrict ih h f (identity h y) s.val rightDeg
    (Delta.ident 1) ((Delta.drop 1).comp (Delta.point 1)) (Delta.ident 1)
    (by decide) (by decide) (by decide)
  rw [deg f s hs 1,pull_id] at a
  exact (a hs rfl).symm

def d012 : Delta 2 3 := ⟨fun i => i.castSucc,by decide⟩
def d123 : Delta 2 3 := ⟨fun i => i.succ,by decide⟩
def d013 : Delta 2 3 := ⟨fun i => if i.val = 2 then 3 else i.castSucc,by decide⟩
def d023 : Delta 2 3 := ⟨fun i => if i.val = 0 then 0 else i.succ,by decide⟩
def d02 : Delta 1 3 := Delta.edge 0 2 (by decide)
def d13 : Delta 1 3 := Delta.edge 1 3 (by decide)
def d03 : Delta 1 3 := Delta.edge 0 3 (by decide)

theorem assoc (ih : Reflected.{u} n) (h : T U)
    (f : Arrow U x y) (g : Arrow U y z) (k : Arrow U z w) :
    multiply h (multiply h f g) k = multiply h f (multiply h g k) := by
  obtain ⟨t,a,b,c⟩ := hit_three h f g k
  have l := mul_restrict ih h f g t d012 (spineEdge 0) (spineEdge 1) d02
    (by decide) (by decide) (by decide) a b
  have r := mul_restrict ih h g k t d123 (spineEdge 1) (spineEdge 2) d13
    (by decide) (by decide) (by decide) b c
  have i := mul_restrict ih h (multiply h f g) k t d023 d02 (spineEdge 2) d03
    (by decide) (by decide) (by decide) l c
  have j := mul_restrict ih h f (multiply h g k) t d013 (spineEdge 0) d13 d03
    (by decide) (by decide) (by decide) a r
  exact Subtype.ext (i.symm.trans j)

noncomputable def trunc (ih : Reflected.{u} n) (h : T U) : Ordinary.Category where
  Obj := Obj U
  Hom := Arrow U
  one := identity h
  mul := multiply h
  left := left_id ih h
  right := right_id ih h
  assoc := assoc ih h

theorem iso_step (ih : Reflected.{u} n) (h : T U) (u : Step Eqv U x y) :
    Nonempty (Ordinary.Iso (trunc ih h) x y) := by
  obtain ⟨t,s,a,b,c,d⟩ := u
  obtain ⟨i,_,l⟩ := (related_iff (globular h) _ _ _ _).mp a
  obtain ⟨j,_,r⟩ := (related_iff (globular h) _ _ _ _).mp b
  let f : Arrow U x y := ⟨_,⟨⟨_,i⟩,rfl⟩⟩
  let g : Arrow U y x := ⟨_,⟨⟨_,j⟩,rfl⟩⟩
  refine ⟨⟨f,g,?_,?_⟩⟩
  · exact Subtype.ext ((mul_face ih h f g t rfl rfl).symm.trans
      ((related_iff (globular h) _ _ _ _).mp c).2.2)
  · exact Subtype.ext ((mul_face ih h g f s r.symm l.symm).symm.trans
      ((related_iff (globular h) _ _ _ _).mp d).2.2)

theorem step_iso (ih : Reflected.{u} n) (h : T U)
    (u : Ordinary.Iso (trunc ih h) x y) : Step Eqv U x y := by
  let f : Arrow U x y := u.to
  let g : Arrow U y x := u.inv
  obtain ⟨t,a,b⟩ := hit_two h f g
  obtain ⟨s,c,d⟩ := hit_two h g f
  have j : label U (pull U diag t) = (identity h x).val :=
    (mul_face ih h f g t a b).trans (congrArg Subtype.val u.unit)
  have k : label U (pull U diag s) = (identity h y).val :=
    (mul_face ih h g f s c d).trans (congrArg Subtype.val u.counit)
  have v : Globular U := globular h
  refine ⟨t,s,?_,?_,?_,?_⟩
  · exact (related_iff v _ _ _ _).mpr
      ⟨represented v f a,represented v f d,a.trans d.symm⟩
  · exact (related_iff v _ _ _ _).mpr
      ⟨represented v g b,represented v g c,b.trans c.symm⟩
  · exact (related_iff v _ _ _ _).mpr
      ⟨represented v (identity h x) j,represented v (identity h x) rfl,j⟩
  · exact (related_iff v _ _ _ _).mpr
      ⟨represented v (identity h y) k,represented v (identity h y) rfl,k⟩

theorem iso_iff (ih : Reflected.{u} n) (h : T U) (x y : Obj U) :
    Eqv U x y ↔ Nonempty (Ordinary.Iso (trunc ih h) x y) := by
  constructor
  · intro t
    change Closure _ _ _ at t
    induction t with
    | step u => exact iso_step ih h u
    | refl => exact ⟨.refl _⟩
    | sym _ a => exact ⟨(Classical.choice a).symm⟩
    | trans _ _ a b => exact ⟨(Classical.choice a).trans (Classical.choice b)⟩
  · rintro ⟨e⟩
    exact Closure.step (step_iso ih h e)

/-- The global edge label with prescribed endpoints is precisely the
quotient of the actual hom by equivalence of objects. -/
def homClass (U : Space (n+1)) (x y : Obj U) :
    Classes (fibre U (pair U x y)) → Arrow U x y :=
  let i : Hom (fibre U (pair U x y)) (layer U 1) :=
    ⟨fun a => a.val, fun _ _ _ => rfl⟩
  fun t => ⟨clMap i t,by
    obtain ⟨z,rfl⟩ := Quotient.exists_rep t
    exact ⟨z,rfl⟩⟩

theorem homClass_bijective (g : Globular U) (x y : Obj U) :
    Function.Injective (homClass U x y) ∧ Function.Surjective (homClass U x y) := by
  constructor
  · intro i j e
    obtain ⟨a,rfl⟩ := Quotient.exists_rep i
    obtain ⟨b,rfl⟩ := Quotient.exists_rep j
    exact cl_eq.mpr (eqv_pull a b (congrArg Subtype.val e) g)
  · intro f
    obtain ⟨z,hz⟩ := f.property
    exact ⟨cl _ z,Subtype.ext hz⟩

end WeakUnits.Tamsamani.Recursive.Essential
