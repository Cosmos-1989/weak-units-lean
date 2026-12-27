module
public import WeakUnits.SelectedObjects

@[expose] public section

/-! # Simultaneously covering a small family of grids in both simplicial directions -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

open Ordinary (RelFun Relative)
open Theta.Indexed (WeakChange)
open Theta.Indexed.SmallTests (full inclusion)
variable {C D : Relative.{1,0}} {I : Type}
namespace Selected

variable (x : I → C.Obj)

def sub : Part (nerve C) where
  has a := ∀ i j, on x (a.val.atPos i j)
  stable _ _ _ h := fun _ _ => h _ _

def lift : Hom (sub x).obj (nerve (Coreflection.full C (on x))) where
  app a := ⟨{
    atPos := fun i j => ⟨a.val.val.atPos i j,a.property i j⟩
    act := fun s t => a.val.val.act s t
    unit := a.val.val.unit
    law := fun i j s t => a.val.val.law i j s t },a.val.property⟩
  nat _ _ _ := rfl

def index : Hom (sub x).obj (nerve (rel x)) := (lift x).comp (nerveMap (shrink x))

theorem factor : (index x).comp (nerveMap (expand x)) = incl (sub x) := by
  change (lift x).comp (nerveMap ((shrink x).follow (expand x))) = _
  rw [shrink_expand]
  rfl

variable (d : Family (nerve C))
abbrev Places := Σ i : d.I, Fin (d.degree i + 1) × Fin ((d.shape i).1 + 1)

def objects (t : Places d) : C.Obj := (d.val t.1).val.atPos t.2.1 t.2.2

theorem supported : d.In (sub (objects d)) :=
  fun r i j => ⟨⟨r,i,j⟩,rfl⟩

/-- The homotopy is simultaneous in both indices. No compatibility
    between different chosen families is assumed. -/
theorem localize {F : RelFun C C}
    (h : ∀ {I : Type} (x : I → C.Obj),
      Homotopic (nerveMap (expand x)) (nerveMap ((expand x).follow F))) :
    Local (Hom.id (nerve C)) (nerveMap F) := by
  intro a
  refine ⟨sub (objects a),supported a,?_⟩
  have j := (h (objects a)).pre (index _)
  change Homotopic ((index _).comp (nerveMap (expand (objects a))))
    (((index _).comp (nerveMap (expand (objects a)))).comp (nerveMap F)) at j
  rw [factor] at j
  exact j

end Selected

end
end WeakUnits.Rezk.Kan
