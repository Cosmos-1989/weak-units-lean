module
public import WeakUnits.FibrantAugmentation

@[expose] public section

/-! # Restriction of injective diagrams across an isomorphism of wide subcategories -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}


namespace Index
variable {D : Cat} {V : Wide D} {x y z : C.Obj}

def identity (W : Wide C) : Index W W :=
  ⟨⟨id,id,fun _ => rfl,fun _ _ => rfl⟩,fun h => h⟩

theorem ext {F G : Index W V} (o : ∀ x, F.obj x = G.obj x)
    (a : ∀ {x y} (f : C.hom x y), HEq (F.map f) (G.map f)) : F = G := by
  rcases F with ⟨⟨i,m,_,_⟩,_⟩
  rcases G with ⟨⟨j,n,_,_⟩,_⟩
  change ∀ x, i x = j x at o
  cases funext o
  have e : @m = @n := funext fun _ => funext fun _ => funext fun f => eq_of_heq (a f)
  cases e
  rfl

theorem descend {A B R : Space W} (i : Mor A B) (b : Mor A R) (F : Index W W)
    (e : F = identity W) (h : ∃ d, (i.pull F).seq d = b.pull F) :
    ∃ d, i.seq d = b := by
  subst F
  exact h

theorem along_inverse (F : Index W V) (G : Index V W) (l : F.seq G = identity W)
    (r : G.seq F = identity V) {R : Space V} (k : Fibrant R) : Fibrant (R.pull F) := by
  intro A B i m t b
  have w : Fibrant (R.pull (G.seq F)) := by rw [r]; exact k
  obtain ⟨d,v⟩ := w (i.pull G) (fun x => m _) (fun x => t _) (b.pull G)
  exact descend i b _ l ⟨d.pull F,congrArg (fun s => Mor.pull s F) v⟩

structure Bijective (F : Index W V) : Prop where
  injective : Function.Injective F.obj
  onto : ∀ x, ∃ y, F.obj y = x
  faithful : ∀ {x y}, Function.Injective (@F.map x y)
  full : ∀ {x y} (g : D.hom (F.obj x) (F.obj y)), ∃ f, F.map f = g
  reflect : ∀ {x y} (f : C.hom x y), V.has (F.map f) → W.has f

def carry {a b : C.Obj} (i : a = x) (j : b = y) (f : C.hom x y) : C.hom a b := by
  subst a b
  exact f

theorem carry_eq {a b : C.Obj} (i : a = x) (j : b = y) (f : C.hom x y) :
    HEq (carry i j f) f := by subst a b; rfl

theorem carry_keeps {a b : C.Obj} (i : a = x) (j : b = y) {f : C.hom x y}
    (h : W.has f) : W.has (carry i j f) := by subst a b; exact h

theorem carry_unit {a : C.Obj} (i : a = x) :
    carry i i (C.unit x) = C.unit a := by subst a; rfl

theorem carry_mul {a b c : C.Obj} (i : a = x) (j : b = y) (k : c = z)
    (f : C.hom x y) (g : C.hom y z) :
    carry i k (C.mul f g) = C.mul (carry i j f) (carry j k g) := by subst a b c; rfl

theorem reflect_eq {F : Index W V} (w : Bijective F)
    {a b : C.Obj} (i : a = x) (j : b = y) {f : C.hom a b} {g : C.hom x y}
    (e : HEq (F.map f) (F.map g)) : HEq f g := by
  subst a b
  exact heq_of_eq (w.faithful (eq_of_heq e))

end Index
end
end WeakUnits.Theta.Positive
