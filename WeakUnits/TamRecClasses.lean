module
public import WeakUnits.TamRecComparison

@[expose] public section

/-!
# Segal maps on equivalence classes

Quotienting the inner diagrams by equivalence of objects produces
ordinary Segal bijections. Surjectivity follows immediately from the
essential image. Injectivity uses reflection of equivalence by hom
equivalences one dimension down. We isolate exactly that induction
step here.
-/
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u
variable {n m r s : Nat} {X Y : Space.{u} n} {U V : Space.{u} (n+1)}

def relation (X : Space n) : Setoid (Obj X) :=
  ⟨Eqv X,⟨refl,sym,trans⟩⟩
abbrev Classes (X : Space n) := Quotient (relation X)
def cl (X : Space n) (x : Obj X) : Classes X := Quotient.mk _ x

theorem cl_eq {x y : Obj X} : cl X x = cl X y ↔ Eqv X x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := relation X) h⟩

def clMap (f : Hom X Y) : Classes X → Classes Y :=
  Quotient.lift (fun x => cl Y (f.app x)) (fun _ _ h => cl_eq.mpr (eqv_map f h))

def Reflected (n : Nat) : Prop :=
  ∀ {X Y : Space.{u} n} {f : Hom X Y}, T X → T Y → DK f →
    ∀ x y : Obj X, Eqv Y (f.app x) (f.app y) → Eqv X x y

abbrev Label (U : Space (n+1)) (m : Nat) := Classes (layer U m)
def label (U : Space (n+1)) {m} (t : Cell U m) : Label U m := cl (layer U m) t
def pull (U : Space (n+1)) (d : Delta r m) (t : Cell U m) : Cell U r :=
  U.res (join d (Op.ident (zero n))) (Delta.ident 0) t

theorem pull_comp (U : Space (n+1)) (d : Delta r m) (e : Delta s r) (t : Cell U m) :
    pull U e (pull U d t) = pull U (e.comp d) t := by
  unfold pull
  rw [U.comp]
  change U.res (join (e.comp d) (Op.comp (Op.ident (zero n)) (Op.ident (zero n)))) _ _ = _
  rw [Op.id_comp]
  rfl

theorem pull_id (U : Space (n+1)) (t : Cell U m) : pull U (Delta.ident m) t = t :=
  U.ident t

theorem pull_over {a : Tuple U m} {t : Cell U m} (h : Over U a t) (d : Delta r m) :
    Over U (a ∘ d.app) (pull U d t) :=
  ((fibreMap U a d).app (p := zero n) (k := 0) ⟨t,h⟩).property

theorem eqv_pull {a : Tuple U m} (x y : Obj (fibre U a))
    (h : label U x.val = label U y.val) (g : Globular U) :
    Eqv (fibre U a) x y :=
  reflect (splitLayer g m) x y (cl_eq.mp h)

theorem hit (h : T U) (a : Tuple U m)
    (b : Fin m → Label U 1)
    (hb : ∀ i, ∃ z : Obj (edgeFibre a i), label U z.val = b i) :
    ∃ z : Obj (fibre U a), ∀ i, label U (pull U (spineEdge i) z.val) = b i := by
  obtain ⟨x,hx⟩ := Classical.skolem.mp hb
  have w : DK (segalMap a) := ((criterion U).mp h).2.2 m a
  have choose : ∃ z : Obj (fibre U a), Eqv _ ((segalMap a).app z) x := by
    cases n with
    | zero =>
      obtain ⟨z,rfl⟩ := (w _ _).2 x
      exact ⟨_,refl _⟩
    | succ => exact w.1 x
  obtain ⟨z,hz⟩ := choose
  refine ⟨z,fun i => Eq.trans ?_ (hx i)⟩
  exact cl_eq.mpr (eqv_map ((splitLayer (globular h) 1).inj _)
    (eqv_map (proj (edgeFibre a) i) hz))

theorem uniqueness (ih : Reflected.{u} n) (h : T U) {a : Tuple U m}
    (x y : Obj (fibre U a)) (b : ∀ i : Fin m,
      label U (pull U (spineEdge i) x.val) = label U (pull U (spineEdge i) y.val)) :
    Eqv (fibre U a) x y := by
  have u : T (product (edgeFibre a)) :=
    product_T (A := edgeFibre a) (List.finRange m) (fun i => List.mem_finRange i)
      (fun i => fibre_T h (a ∘ (spineEdge i).app))
  apply ih (fibre_T h a) u (((criterion U).mp h).2.2 m a)
  apply (eqv_product (List.finRange m) (fun i => List.mem_finRange i) _ _).mpr
  intro i
  exact eqv_pull _ _ (b i) (globular h)

abbrev Arrow (U : Space (n+1)) (x y : Obj U) :=
  {b : Label U 1 // ∃ t : Obj (fibre U (pair U x y)), label U t.val = b}

theorem same_tuple (g : Globular U) {a b : Tuple U m}
    (x : Obj (fibre U a)) (y : Obj (fibre U b)) (h : label U x.val = label U y.val) :
    a = b := separated (splitLayer g m) x y (cl_eq.mp h)

theorem represented (g : Globular U) {x y : Obj U} (f : Arrow U x y) {t : Cell U 1}
    (e : label U t = f.val) : Over U (pair U x y) t := by
  obtain ⟨z,hz⟩ := f.property
  have h : Over U (tuple U t) t := over_of_good (g t)
  have a := same_tuple g (a := tuple U t) (b := pair U x y) ⟨t,h⟩ z (e.trans hz.symm)
  exact a ▸ h

theorem related_iff (g : Globular U) (x y : Obj U) (a b : Cell U 1) :
    Related Eqv x y a b ↔ Over U (pair U x y) a ∧
      Over U (pair U x y) b ∧ label U a = label U b := by
  constructor
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact ⟨i.property,j.property,cl_eq.mpr
      (eqv_map ((splitLayer g 1).inj (pair U x y)) h)⟩
  · rintro ⟨ha,hb,e⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl,rfl,eqv_pull _ _ e g⟩

def tri (U : Space (n+1)) (x y z : Obj U) : Tuple U 2 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

def tet (U : Space (n+1)) (x y z w : Obj U) : Tuple U 3 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w

theorem pair_ext {a b : Tuple U 1} (h : a 0 = b 0) (t : a 1 = b 1) : a = b := by
  funext i
  have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  rcases hi with rfl | rfl
  · exact h
  · exact t

variable {x y z w : Obj U}

theorem hit_two (h : T U) (f : Arrow U x y) (g : Arrow U y z) :
    ∃ t : Cell U 2, label U (pull U (spineEdge 0) t) = f.val ∧
      label U (pull U (spineEdge 1) t) = g.val := by
  let b : Fin 2 → Label U 1 := fun i => if i.val = 0 then f.val else g.val
  let a := tri U x y z
  have hb (i : Fin 2) : ∃ s : Obj (edgeFibre a i), label U s.val = b i := by
    have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    unfold edgeFibre
    rcases hi with rfl | rfl
    · have e : a ∘ (spineEdge 0).app = pair U x y := pair_ext rfl rfl
      rw [e]
      exact f.property
    · have e : a ∘ (spineEdge 1).app = pair U y z := pair_ext rfl rfl
      rw [e]
      exact g.property
  obtain ⟨t,ht⟩ := hit h a b hb
  exact ⟨t.val,ht 0,ht 1⟩

theorem hit_three (h : T U) (f : Arrow U x y) (g : Arrow U y z) (k : Arrow U z w) :
    ∃ t : Cell U 3, label U (pull U (spineEdge 0) t) = f.val ∧
      label U (pull U (spineEdge 1) t) = g.val ∧
      label U (pull U (spineEdge 2) t) = k.val := by
  let b : Fin 3 → Label U 1 :=
    fun i => if i.val = 0 then f.val else if i.val = 1 then g.val else k.val
  let a := tet U x y z w
  have hb (i : Fin 3) : ∃ s : Obj (edgeFibre a i), label U s.val = b i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    unfold edgeFibre
    rcases hi with rfl | rfl | rfl
    · have e : a ∘ (spineEdge 0).app = pair U x y := pair_ext rfl rfl
      rw [e]
      exact f.property
    · have e : a ∘ (spineEdge 1).app = pair U y z := pair_ext rfl rfl
      rw [e]
      exact g.property
    · have e : a ∘ (spineEdge 2).app = pair U z w := pair_ext rfl rfl
      rw [e]
      exact k.property
  obtain ⟨t,ht⟩ := hit h a b hb
  exact ⟨t.val,ht 0,ht 1,ht 2⟩

def diag : Delta 1 2 := Delta.edge 0 2 (by decide)

theorem vertices (u : Globular U) (f : Arrow U x y) (g : Arrow U y z)
    (t : Cell U 2) (a : label U (pull U (spineEdge 0) t) = f.val)
    (b : label U (pull U (spineEdge 1) t) = g.val) : Over U (tri U x y z) t := by
  have l : tuple U t ∘ (spineEdge 0).app = pair U x y :=
    (Over.unique (pull_over (over_of_good (u t)) (spineEdge 0))).symm.trans
      (Over.unique (represented u f a))
  have r : tuple U t ∘ (spineEdge 1).app = pair U y z :=
    (Over.unique (pull_over (over_of_good (u t)) (spineEdge 1))).symm.trans
      (Over.unique (represented u g b))
  have e : tuple U t = tri U x y z := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl
    · exact congrFun l 0
    · exact congrFun l 1
    · exact congrFun r 1
  exact e ▸ over_of_good (u t)

def Triangles (U : Space (n+1)) (f g : Label U 1) :=
  {t : Cell U 2 // label U (pull U (spineEdge 0) t) = f ∧
    label U (pull U (spineEdge 1) t) = g}

noncomputable def chosen (h : T U) (f : Arrow U x y) (g : Arrow U y z) :
    Triangles U f.val g.val :=
  ⟨Classical.choose (hit_two h f g),Classical.choose_spec (hit_two h f g)⟩

noncomputable def multiply (h : T U) (f : Arrow U x y) (g : Arrow U y z) : Arrow U x z :=
  ⟨label U (pull U diag (chosen h f g).val),by
    have e : tri U x y z ∘ diag.app = pair U x z := pair_ext rfl rfl
    have ht := pull_over (vertices (globular h) f g (chosen h f g).val
      (chosen h f g).property.1 (chosen h f g).property.2) diag
    rw [e] at ht
    exact ⟨⟨_,ht⟩,rfl⟩⟩

theorem mul_face (ih : Reflected.{u} n) (h : T U) (f : Arrow U x y) (g : Arrow U y z)
    (t : Cell U 2) (a : label U (pull U (spineEdge 0) t) = f.val)
    (b : label U (pull U (spineEdge 1) t) = g.val) :
    label U (pull U diag t) = (multiply h f g).val := by
  let s := chosen h f g
  have e := vertices (globular h) f g t a b
  have j := vertices (globular h) f g s.val s.property.1 s.property.2
  have v : Eqv (fibre U (tri U x y z)) ⟨t,e⟩ ⟨s.val,j⟩ := by
    apply uniqueness ih h
    intro i
    have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    rcases hi with rfl | rfl
    · exact a.trans s.property.1.symm
    · exact b.trans s.property.2.symm
  exact cl_eq.mpr (eqv_map ((splitLayer (globular h) 1).inj _)
    (eqv_map (fibreMap U (tri U x y z) diag) v))

end WeakUnits.Tamsamani.Recursive.Essential
