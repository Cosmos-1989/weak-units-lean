module
public import WeakUnits.OuterProducts

@[expose] public section

/-! # Associativity and unit laws from the three-column restriction -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval.Enriched
variable (s : Spine K) {a b c : (homs K).obj x}

theorem both {A B D : Type} (f : A → B → D) {a a' : A} {b b' : B}
    (p : a = a') (q : b = b') : f a b = f a' b' := by cases p; cases q; rfl

theorem entry_product (t : K.obj X) (p : Pick x X) (i j k) (u : i ≤ j) (v : j ≤ k)
    (h : k ≤ X.len) :
    product s (entry t p i j u (Nat.le_trans v h)) (entry t p j k v h) =
      entry t p i k (Nat.le_trans u v) h := by
  let f := triangle i j k u v h
  exact (both (product s)
    (part_res t p f (i := 0) (j := 1) (by decide) (by decide)).symm
    (part_res t p f (i := 1) (j := 2) (by decide) (by decide)).symm).trans
    ((product_eq s (K.res (test f p) t)).trans
      (part_res t p f (i := 0) (j := 2) (by decide) (by decide)))

theorem part_join (t : K.obj (rep x n)) (i j k) (u : i ≤ j) (v : j ≤ k) (h : k ≤ n) :
    product s (part K x n t i j u (Nat.le_trans v h)) (part K x n t j k v h) =
      part K x n t i k (Nat.le_trans u v) h :=
  entry_product s t (allId x n) _ _ _ _ _ _

noncomputable def idle (K : SetPre (wreath C)) (x : C.Obj) (o : K.obj (pt C)) :
    (homs K).obj x := K.res ((wreath C).last (susp x)) o

theorem idle_end (o : K.obj (pt C)) (f : Hom (pt C) (susp x)) :
    K.res f (idle K x o) = o :=
  (K.comp _ _ _).trans ((congrArg (fun g => K.res g o)
    (((wreath C).unique _).trans ((wreath C).unique ((wreath C).unit (pt C))).symm)).trans
      (K.ident o))

theorem entry_idle (t : K.obj X) (p : Pick x X) (i hi) :
    entry t p i i (Nat.le_refl _) hi = idle K x (K.res (vertex X i hi) t) :=
  (congrArg (fun g => K.res g t) (ray_zero _ _ _)).trans (K.comp _ _ _).symm

theorem product_left (a : (homs K).obj x) : product s (idle K x (src K a)) a = a :=
  (both (product s) (entry_idle a (allId x 1) 0 (Nat.zero_le _)).symm
    (part_single a).symm).trans ((part_join s (n := 1) (x := x) a 0 0 1 (by decide)
      (by decide) (by decide)).trans (part_single _))

theorem product_right (a : (homs K).obj x) : product s a (idle K x (dst K a)) = a :=
  (both (product s) (part_single a).symm
    (entry_idle a (allId x 1) 1 (Nat.le_refl _)).symm).trans
      ((part_join s (n := 1) (x := x) a 0 1 1 (by decide) (by decide) (by decide)).trans
        (part_single _))

theorem product_span (h : dst K a = src K b) :
    product s a b = part K x 2 (s.build (double h)) 0 2 (by decide) (by decide) := by
  unfold product
  exact dite_eq_left h

theorem product_src (h : dst K a = src K b) : src K (product s a b) = src K a := by
  rw [product_span s h]
  exact (entry_left _ (allId x 2) _ _ _ _).trans (s.obj (double h) _ _)

theorem product_dst (h : dst K a = src K b) : dst K (product s a b) = dst K b := by
  rw [product_span s h]
  exact (entry_right _ (allId x 2) _ _ _ _).trans (s.obj (double h) _ _)

theorem product_assoc (h : dst K a = src K b) (g : dst K b = src K c) :
    product s (product s a b) c = product s a (product s b c) := by
  let p := triple h g
  let t := s.build p
  have first : part K x 3 t 0 1 (by decide) (by decide) = a :=
    (part_adj t (0 : Fin 3)).trans (s.col p _)
  have second : part K x 3 t 1 2 (by decide) (by decide) = b :=
    (part_adj t (1 : Fin 3)).trans (s.col p _)
  have third : part K x 3 t 2 3 (by decide) (by decide) = c :=
    (part_adj t (2 : Fin 3)).trans (s.col p _)
  rw [← first,← second,← third,part_join,part_join,part_join,part_join]

end WeakUnits.Theta.Strings
