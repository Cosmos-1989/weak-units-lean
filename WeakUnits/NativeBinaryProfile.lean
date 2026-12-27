module
public import WeakUnits.PureColumns
public import WeakUnits.PureBinaryPorts

@[expose] public section

/-! # A pure presentation of a specified binary composition -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Theta.Positive.PureSite.Binary
open Native.String (bead bin bead_mul)
noncomputable section
variable {B : Type} {n d : Nat} {S : Signature B d} {i : Fin 4} {a b c : B} {A : Layer S}

def binaryProfile (i : Fin n) : Profile n :=
  ⟨shape n i, isPure n i, isTall n i⟩

abbrev getInput {i : Fin n} (N : System S (site n))
    (s : (N.atShape (shape n i)).X a) (j : Fin 2) :=
  (N.pull (input n i j) (inert_mem n _ (input_inert _ _ _))).val a s

def PresentsBinary (N : System S (site n)) (i : Fin n)
    (u v w : (headLayer N).X a) : Prop :=
  ∃ s : (N.atShape (shape n i)).X a, getInput (i := i) N s 0 = u ∧
    getInput (i := i) N s 1 = v ∧ total N (binaryProfile i) s = w

namespace PresentsBinary
variable (N : System A.next (site n)) (h : d < 4)

abbrev raise {e : A.Ends} (s : (headLayer N).X e) :
    (headLayer (grow h N)).X e.wall := bead (N := N) (x := (topGlobe n).obj) s

theorem zero {u v w : A.X a} (s : Cells.Hom (headLayer N) u v)
    (t : Cells.Hom (headLayer N) v w) :
    PresentsBinary (grow h N) 0 (raise N h (e := bd u v) s) (raise N h (e := bd v w) t)
      (raise N h (e := bd u w) ((headLayer N).op (Native.high h u v w) s t)) :=
  ⟨bin (N := N) (x := (topGlobe n).obj) (u := u) (v := v) (w := w) s t,
    Native.String.fst (N := N) (x := (topGlobe n).obj) (u := u) (v := v) (w := w) s t h,
    Native.String.snd (N := N) (x := (topGlobe n).obj) (u := u) (v := v) (w := w) s t h,
    total_bin (N := N) (u := u) (v := v) (w := w) h s t⟩

theorem raise_input (i : Fin n) {e : A.Ends}
    (s : (N.atShape (shape n i)).X e) (j : Fin 2) :
    getInput (i := i.succ) (grow h N) (bead (N := N) (x := shape n i) s) j =
      raise N h (getInput (i := i) N s j) := by
  have equiv {f g : (theta (n+1)).hom (topGlobe (n+1)).obj (shape (n+1) i.succ)}
      (p : (site (n+1)).has f) (q : (site (n+1)).has g) (r : f = g) :
      (grow h N).pull f p = (grow h N).pull g q := by cases r; rfl
  refine Eq.trans (congrArg (fun z => Step.val z e.wall (bead (N := N) (x := shape n i) s))
    (equiv (f := input (n+1) i.succ j) (inert_mem _ _ (input_inert _ _ _))
      (up_mem (inert_mem _ _ (input_inert n i j))) (Strings.single (input n i j)))) ?_
  exact Native.String.up (N := N) h s (input n i j) (inert_mem n _ (input_inert _ _ _))

theorem succ {i : Fin n} {e : A.Ends} {u v w : (headLayer N).X e}
    (p : PresentsBinary N i u v w) :
    PresentsBinary (grow h N) i.succ (raise N h u) (raise N h v) (raise N h w) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := p
  exact ⟨bead (N := N) (x := shape n i) s,raise_input N h i s 0,raise_input N h i s 1,
    total_bead h (binaryProfile i) s⟩

theorem raise_mul (p : S.P i a b c) {r s : A.X a} {t u : A.X b}
    (x : (headLayer N).X (bd r s)) (y : (headLayer N).X (bd t u)) :
    (headLayer (grow h N)).op p (raise N h (e := bd r s) x) (raise N h (e := bd t u) y) =
      raise N h (e := bd (A.op p r t) (A.op p s u))
        ((headLayer N).op (Native.low p r s t u) x y) :=
  bead_mul (N := N) (x := (topGlobe n).obj) p (r := r) (s := s) (t := t) (u := u) x y

end PresentsBinary

end
end WeakUnits.Cells.Native
