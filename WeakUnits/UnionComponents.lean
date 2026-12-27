module
public import WeakUnits.LayerwiseBridge

@[expose] public section

/-! # Unions of vertical components and their homotopy lifting property -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def Closed (U : Part A) : Prop :=
  ∀ {p k l} (s : Delta k l) (x : A.pt p l), U.has (A.res (Op.ident p) s x) → U.has x

def Lands (U : Part B) (f : Hom A B) :=
  ∀ {p k} (x : A.pt p k), U.has (f.app x)

def land {U : Part B} (f : Hom A B) (h : Lands U f) : Hom A U.obj :=
  ⟨fun x => ⟨_,h x⟩,fun b s x => Subtype.ext (f.nat b s x)⟩

def pullback (f : Hom A B) (U : Part B) : Part A where
  has x := U.has (f.app x)
  stable b s x h := (f.nat b s x).symm ▸ U.stable b s h

theorem Closed.pre {U : Part B} (e : Closed U) (f : Hom A B) : Closed (pullback f U) :=
  fun s x h => e s _ ((f.nat _ s x) ▸ (show U.has (f.app (A.res _ s x)) from h))

variable {U : Part B}

theorem Closed.contains (e : Closed U) {x : A.pt p l}
    (s : Delta k l) (v : U.has (f.app (A.res (Op.ident p) s x))) : U.has (f.app x) :=
  e s _ ((f.nat _ s x) ▸ v)

theorem Closed.on_cylinder {T : Space.{u} n} (e : Closed U) {b : Hom (cylinder T) B}
    (i : Fin 2) (a : Lands U (evaluate b i)) : Lands U b := by
  intro p k x
  let v := T.res (Op.ident p) (Delta.point 0) x.2
  let y : (cylinder T).pt p 1 := (Delta.ident 1,T.res (Op.ident p) (Delta.drop 1) v)
  have atV (j : Fin 2) : (cylinder T).res (Op.ident p) (Delta.point j) y = (atTime j 0,v) := by
    refine Prod.ext rfl ?_
    refine (T.comp (Op.ident p) (Op.ident p) (Delta.point j) (Delta.drop 1) v).trans ?_
    rw [Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0)]
    exact T.ident _
  have h : (pullback b U).has y :=
    e.contains (f := b) (Delta.point i) (x := y) (by rw [atV]; exact a v)
  have k := (pullback b U).stable (Op.ident p) (Delta.point (x.1.app 0)) h
  rw [atV] at k
  exact e.contains (f := b) (Delta.point 0) (x := x) k

theorem Closed.fibre (e : Closed U) : FibreMap (incl U) := by
  rintro _ ⟨T,V,i,rfl⟩ a b h
  have ok : Lands U b := by
    apply e.on_cylinder i
    intro p k x
    let v : (tube V i).obj.pt p k := ⟨(atTime i k,x),.inr rfl⟩
    exact (congrArg (fun t => U.has t) (app_eq h v)).mp (a.app v).property
  exact ⟨land b ok,Hom.ext (fun x => Subtype.ext (app_eq h x).symm),rfl⟩

theorem Closed.iff {g : Hom A B} (e : Closed U) (p : Homotopic f g) :
    Lands U f ↔ Lands U g := by
  induction p with
  | edge m =>
    exact ⟨fun a {_ _} x => e.on_cylinder (b := m) 0 a (atTime 1 _,x),
      fun a {_ _} x => e.on_cylinder (b := m) 1 a (atTime 0 _,x)⟩
  | refl => exact Iff.rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end
end WeakUnits.Rezk.Kan
