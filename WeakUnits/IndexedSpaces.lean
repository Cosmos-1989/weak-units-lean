module
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # Products of arbitrary small families of Kan complexes preserve homotopy equivalences -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
variable {I : Type} {E F : I → Simp}

def pi (E : I → Simp) : Simp where
  obj n := ∀ i, (E i).obj n
  act u t i := (E i).act u (t i)
  ident t := funext fun i => (E i).ident (t i)
  comp u v t := funext fun i => (E i).comp u v (t i)

def atCoord (E : I → Simp) (i : I) : Map (pi E) (E i) :=
  ⟨fun t => t i,fun _ _ => rfl⟩

def map (f : ∀ i, Map (E i) (F i)) : Map (pi E) (pi F) :=
  ⟨fun t i => (f i).app (t i),fun u t => funext fun i => (f i).natural u (t i)⟩

theorem kan (h : ∀ i, KanObject (E i)) : KanObject (pi E) := by
  intro K U V j w a
  have l (i : I) := h i j w (a.post (atCoord E i))
  exact ⟨⟨fun t b i => (l i).choose.val t b,fun u t b => funext fun i =>
    (l i).choose.natural u t b⟩,PartialMap.ext fun t b => funext fun i =>
      val_eq (l i).choose_spec t b⟩

theorem lift {f : ∀ i, Map (E i) (F i)} (h : ∀ i, TrivialFibration (f i)) :
    TrivialFibration (map f) := by
  intro K U V j a b e
  have l (i : I) := h i j (a.post (atCoord E i)) (b.post (atCoord F i))
    (PartialMap.ext fun x t => congrFun (val_eq e x t) i)
  exact ⟨⟨fun t b i => (l i).choose.val t b,fun u t b => funext fun i =>
    (l i).choose.natural u t b⟩,PartialMap.ext fun t b => funext fun i =>
      val_eq (l i).choose_spec.1 t b,PartialMap.ext fun t b => funext fun i =>
        val_eq (l i).choose_spec.2 t b⟩

open MappingPath (first last sectionMap obj)
theorem equiv {f : ∀ i, Map (E i) (F i)} (h : ∀ i, HEquiv (f i))
    (k : ∀ i, KanObject (E i)) (l : ∀ i, KanObject (F i)) : HEquiv (map f) := by
  have w : HEquiv (map (fun i => sectionMap (f i))) :=
    HEquiv.cancel_right (HEquiv.of_trivial
      (lift (f := fun i => first (f i)) (fun i => MappingPath.trivial _ (l i))))
      (show HEquiv (identity (pi E)) from ⟨identity _,.refl _,.refl _⟩)
  have r : HEquiv (map (fun i => last (f i))) :=
    HEquiv.of_trivial (lift (fun i => MappingPath.end_trivial (k i) (l i) (h i)))
  exact (congrArg HEquiv (Map.ext
    (f := (map (fun i => sectionMap (f i))).thenMap (map (fun i => last (f i)))) (g := map f)
    fun t => funext fun i =>
    congrArg (fun a => Map.app a (t i)) (MappingPath.factored (f i)))).mp (w.comp r)
end Families
end WeakUnits.Pasting
