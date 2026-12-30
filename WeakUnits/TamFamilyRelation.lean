module
public import WeakUnits.TamObjectSteps

@[expose] public section

/-! # Assembling equivalence witnesses in the fibre of a product -/
namespace WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
open Transfer
universe u
variable {n m : Nat} {I : Type u} {A B : I → Space.{u} n}
    {U : I → Space.{u} (n+1)}

def Joint (n : Nat) : Prop :=
  ∀ {I : Type u} {A : I → Space.{u} n}, (∀ i, T (A i)) →
    ∀ x y : Obj (product A), (∀ i, Eqv (A i) (x i) (y i)) → Eqv (product A) x y

def together (x y : Obj (product U)) (v : ∀ i, Obj (coordinate x y i)) :
    Obj (fibre (product U) (pair (product U) x y)) :=
  ⟨fun i => (v i).val,fun j => funext fun i => (v i).property j⟩

theorem joint_relation (ih : Joint.{u} n) (h : ∀ i, T (U i))
    (x y : Obj (product U)) (a b : Cell (product U) 1)
    (e : ∀ i, Related Eqv (x i) (y i) (a i) (b i)) : Related Eqv x y a b := by
  obtain ⟨v,hv⟩ := Classical.skolem.mp (fun i => restrict_relation x y a b i (e i))
  obtain ⟨w,hw⟩ := Classical.skolem.mp hv
  let F := separate_iso (pair (product U) x y)
  refine ⟨together x y v,together x y w,funext (fun i => (hw i).1),
    funext (fun i => (hw i).2.1),?_⟩
  have r : Eqv (product (coordinate x y)) v w :=
    ih (coordinate_valid h x y) v w (fun i => (hw i).2.2)
  have d := eqv_map (inverse F) r
  have h₁ : (inverse F).app (p := zero n) (k := 0) v = together x y v :=
    forth F (together x y v)
  have h₂ : (inverse F).app (p := zero n) (k := 0) w = together x y w :=
    forth F (together x y w)
  exact h₁ ▸ h₂ ▸ d

end WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
