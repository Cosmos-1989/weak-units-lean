module
public import WeakUnits.PurePathExtension

@[expose] public section

/-! # The two inputs of each binary product -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Collapse.Wreath

def input : (n : Nat) → (i : Fin n) → Fin 2 → (theta n).hom (topGlobe n).obj (shape n i)
  | 0, i, _ => Fin.elim0 i
  | n+1, i, j => Fin.cases
      (edge (X := block 2 (topGlobe n).obj) j ((theta n).unit (topGlobe n).obj))
      (fun k => edge (X := block 1 (shape n k)) (0 : Fin 1) (input n k j)) i

theorem input_inert (n) (i : Fin n) (j) : (Support.thetaSystem n).inert (input n i j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact edge_inert (X := block 2 (topGlobe n).obj) (j := j)
        ((Support.thetaSystem n).inert_id (topGlobe n).obj)
    exact edge_inert (X := block 1 (shape n k)) (j := (0 : Fin 1)) (ih k)

theorem all_inputs (n) (i : Fin n) (f : (theta n).hom (topGlobe n).obj (shape n i))
    (k : (Support.thetaSystem n).inert f) : ∃ j, input n i j = f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert f
    refine Fin.cases ?_ ?_ i
    · intro f k
      obtain ⟨j,g,h,rfl⟩ := inert_single (Support.thetaSystem n)
        (X := block 2 (topGlobe n).obj) (x := (topGlobe n).obj) (f := f) k
      have t : g = (theta n).unit (topGlobe n).obj :=
        eq_of_heq ((Support.thetaSystem n).rigid h rfl).2
      subst g
      exact ⟨j,rfl⟩
    intro l f k
    obtain ⟨j,g,h,rfl⟩ := inert_single (Support.thetaSystem n)
      (X := block 1 (shape n l)) (x := (topGlobe n).obj) (f := f) k
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨t,rfl⟩ := ih l g h
    exact ⟨t,rfl⟩

def port (i : Fin n) (j : Fin 2) : Port (pos i) :=
  ⟨⟨input n i j,inert_mem n _ (input_inert _ _ _)⟩,input_inert n i j⟩

theorem onto (i : Fin n) : Function.Surjective (port i) := by
  intro p
  obtain ⟨j,h⟩ := all_inputs n i p.val.val p.property
  exact ⟨j,Subtype.ext (Subtype.ext h)⟩

theorem fixed_entry {C : Cat} {x y : C.Obj} {f g : Hom (susp x) (susp y)}
    (e : f = g) (i : Cross f.outer (0 : Fin 1) (0 : Fin 1)) (j : Cross g.outer (0 : Fin 1) (0 : Fin 1)) :
    f.inner (0 : Fin 1) (0 : Fin 1) i = g.inner (0 : Fin 1) (0 : Fin 1) j := by
  cases e
  rfl

theorem input_injective (n) (i : Fin n) : Function.Injective (input n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · intro j k e
      exact Fin.ext (congrArg (fun f : Hom (susp (topGlobe n).obj)
        (block 2 (topGlobe n).obj) => f.outer.first) e)
    intro l j k e
    apply ih l
    exact fixed_entry (x := (topGlobe n).obj) (y := shape n l) e
      (hit_edge (X := block 1 (shape n l)) (0 : Fin 1) (input n l j))
      (hit_edge (X := block 1 (shape n l)) (0 : Fin 1) (input n l k))

theorem one (i : Fin n) : Function.Injective (port i) :=
  fun _ _ e => input_injective n i (congrArg (fun p : Port (pos i) => p.val.val) e)

theorem binary_path {i : Fin n} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Y.obj (pos i)).obj 0}
    {s : Label ((bound n).sk (pos i)) (Y.level 1)}
    (h : SegalFibrant (system n) Y)
    (rim : ∀ {a} (f : (siteCat n).hom a (pos i)) (k : low n a), Runs e f (lower s f k))
    (left : Matched e s (port i 0).val) (right : Matched e s (port i 1).val) :
    Matched e s (product i) := by
  apply composite_path h (real i) rim
  intro p
  obtain ⟨j,rfl⟩ := onto i p
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · exact left
  exact right

end Binary

end
end WeakUnits.Theta.Positive.PureSite
