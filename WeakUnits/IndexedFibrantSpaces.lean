module
public import WeakUnits.SingleHomotopy

@[expose] public section

/-! # Small products of possibly large vertical spaces -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
namespace Indexed
universe u v w
variable {I : Type} {n : Nat} {A : I → Space.{u} n} {B : I → Space.{v} n}
  {T : Space.{w} n}

def family (A : I → Space.{u} n) : Space.{u} n where
  pt p k := ∀ i, (A i).pt p k
  res b s t i := (A i).res b s (t i)
  ident t := funext fun i => (A i).ident (t i)
  comp a b s t x := funext fun i => (A i).comp a b s t (x i)

def proj (A : I → Space.{u} n) (i : I) : Hom (family A) (A i) :=
  ⟨fun t => t i,fun _ _ _ => rfl⟩

def gather (f : ∀ i, Hom T (A i)) : Hom T (family A) :=
  ⟨fun t i => (f i).app t,fun b s t => funext fun i => (f i).nat b s t⟩

def map (f : ∀ i, Hom (A i) (B i)) : Hom (family A) (family B) :=
  gather fun i => (proj A i).comp (f i)

theorem ext {f g : Hom T (family A)}
    (h : ∀ i, f.comp (proj A i) = g.comp (proj A i)) : f = g :=
  Hom.ext fun t => funext fun i => app_eq (h i) t

theorem fibrant (d : ∀ i, Fibrant (A i)) : Fibrant (family A) := by
  intro t test a b h
  have l (i : I) := d i t test (a.comp (proj A i)) b h
  exact ⟨gather fun i => (l i).choose,ext fun i => (l i).choose_spec.1,
    Hom.ext fun _ => rfl⟩

theorem cylinder_of_path {X : Space.{u} n} {Y : Space.{v} n} {f g : Hom X Y}
    (e : Homotopic f g) (d : Fibrant Y) :
    ∃ w : Hom (cylinder X) Y, evaluate w 0 = f ∧ evaluate w 1 = g := by
  obtain ⟨w,l,r,_⟩ :=
    centred (s := name g) (f := endMap (MapSpace X Y)) rfl (d.mapSpace X) (name f) e.names
  exact ⟨valuePath w,congrArg value l,congrArg value r⟩

theorem together (d : ∀ i, Fibrant (A i)) {f g : Hom T (family A)}
    (h : ∀ i, Homotopic (f.comp (proj A i)) (g.comp (proj A i))) : Homotopic f g := by
  have l (i : I) := cylinder_of_path (h i) (d i)
  exact Homotopic.of_edge (gather fun i => (l i).choose)
    (ext fun i => (l i).choose_spec.1) (ext fun i => (l i).choose_spec.2)

theorem invertible (d : ∀ i, Fibrant (A i)) (e : ∀ i, Fibrant (B i))
    {f : ∀ i, Hom (A i) (B i)} (h : ∀ i, Invertible (f i)) : Invertible (map f) :=
  ⟨map (fun i => (h i).choose),
    together d (fun i => (h i).choose_spec.1.pre (proj A i)),
    together e (fun i => (h i).choose_spec.2.pre (proj B i))⟩

end Indexed
end
end WeakUnits.Rezk.Kan
