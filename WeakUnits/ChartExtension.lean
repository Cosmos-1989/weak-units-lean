module
public import WeakUnits.Charts

@[expose] public section

/-!
# Gluing the comparison over the nerve of refinements

At each rank a value is either already prescribed or is computed on a
chart selected by the first vertex. The value can have both descriptions.
A face can drop that first vertex, in which case the shell equation
ensures compatibility with the preceding stage.
-/
namespace WeakUnits.Theta.Descent.Charts
open Site CutMaps CutMaps.Nerve
open Pasting (Simp Arrow Sub PartialMap)
variable {C : Cat} {T : Pre C} {X : SetPre C} {A : Part X} {I : Thin}
    {Y : Simp} {U V : Sub Y} {m n k : Nat}
    {D : Charts A I} (a : Family T (D.index k) U V)

abbrev Fill (D : Charts A I) (T : Pre C) (V : Sub Y) :=
  ∀ i : D.Cell, Label (full (D.src i)) (power T (D.above V i))

variable (g : Fill D T V)
    (compat : ∀ i, Coherent a i (g i))

def value (i : D.Cell) {x} (s : (D.src i).obj x) (t : (tube I Y).obj n)
    (h : (D.above V i).has t) := PartialMap.val ((g i).val s trivial) t h

include compat in
theorem overlap (i : D.Cell) (_r : D.rank i.val = k)
    {x} (s : (D.src i).obj x) (t : (tube I Y).obj n)
    (h : (D.above V i).has t) (b : (domain (D.index k) U V ((D.map i).app s)).has t) :
    value g i s t h = (a.atSec ((D.map i).app s)).val t b := by
  by_cases e : (D.side i).has s
  · exact Pasting.val_eq (Label.at_eq (compat i).1 s e) t h
  have lt (j) (z : (D.index k).allow ((D.map i).app s) (t.1.app j)) :
      D.rank (t.1.app j) < k := by
    obtain u|⟨_,l,_⟩ := z
    · exact False.elim (e u)
    exact l
  have shell : (D.shell U V k i).has t := ⟨h,Or.imp_right (fun u j => lt j (u j)) b.2⟩
  exact Pasting.val_eq (Label.at_eq (compat i).2 s trivial) t shell

inductive Paint : {x : C.Obj} → {n : Nat} → X.obj x → (tube I Y).obj n →
    (T.obj x).obj n → Prop
  | old {x n} (s : X.obj x) (t : (tube I Y).obj n)
      (h : (domain (D.index k) U V s).has t) : Paint s t ((a.atSec s).val t h)
  | fresh {x n} (i : D.Cell) (r : D.rank i.val = k) (s : (D.src i).obj x)
      (t : (tube I Y).obj n) (h : (D.above V i).has t) :
      Paint ((D.map i).app s) t (value g i s t h)

theorem Paint.total {x} (s : X.obj x) (t : (tube I Y).obj n)
    (h : (domain (D.index (k+1)) U V s).has t) : ∃ z, Paint a g s t z := by
  by_cases b : (domain (D.index k) U V s).has t
  · exact ⟨_,.old s t b⟩
  have na : ¬ A.has s := fun e => b ⟨h.1,.inr fun _ => .inl e⟩
  have nu : ¬ U.has t.2 := fun e => b ⟨h.1,.inl e⟩
  have al := Or.resolve_left h.2 nu
  have w (j) := Or.resolve_left (al j) na
  obtain ⟨p,l,y,e⟩ := w (0 : Fin (n+1))
  let i : D.Cell := ⟨first t.1,p⟩
  have land : (D.above V i).has t := ⟨h.1,fun j => ⟨(w j).choose,le_all _ j⟩⟩
  have r : D.rank i.val = k := by
    apply Nat.le_antisymm (Nat.le_of_lt_succ l)
    apply Nat.le_of_not_gt
    intro small
    refine b ⟨h.1,.inr fun j => .inr ?_⟩
    obtain ⟨p',_,y',e'⟩ := w j
    refine ⟨p',?_,y',e'⟩
    rcases D.order i.val _ i.property p' (le_all t.1 j) with eq|lt
    · exact eq ▸ small
    exact Nat.lt_trans lt small
  exact ⟨_,e ▸ Paint.fresh (a := a) (g := g) i r y t land⟩

include compat in
theorem cells_agree {x} (i j : D.Cell) (ri : D.rank i.val = k) (rj : D.rank j.val = k)
    (u : (D.src i).obj x) (v : (D.src j).obj x)
    (t : (tube I Y).obj n) (h : (D.above V i).has t) (l : (D.above V j).has t)
    (e : (D.map i).app u = (D.map j).app v) :
    value g i u t h = value g j v t l := by
  have old (s : X.obj x) (hs : A.has s) : (domain (D.index k) U V s).has t :=
    ⟨h.1,.inr fun _ => .inl hs⟩
  by_cases b : A.has ((D.map i).app u)
  · refine (overlap a g compat i ri u t h (old _ b)).trans ?_
    have b' : A.has ((D.map j).app v) := e ▸ b
    rw [overlap a g compat j rj v t l (old _ b')]
    have same (w z : X.obj x) (r : A.has w) (s : A.has z) (q : w = z) :
        (a.atSec w).val t (old _ r) = (a.atSec z).val t (old _ s) := by subst z; rfl
    exact same _ _ b b' e
  have major (p : D.Cell) (r : D.rank p.val = k) (d : (D.above V p).has t) :
      p.val = first t.1 ∨ D.rank (first t.1) < k :=
    (D.order _ _ p.property (d.2 (0 : Fin (n+1))).1
      (d.2 (0 : Fin (n+1))).2).imp_right (fun u => r ▸ u)
  by_cases lt : D.rank (first t.1) < k
  · have shell (p : D.Cell) (d : (D.above V p).has t) : (D.shell U V k p).has t := by
      refine ⟨d,.inr fun l => ?_⟩
      rcases D.order _ _ (h.2 (0 : Fin (n+1))).1 (h.2 l).1 (le_all t.1 l) with eq|less
      · exact (congrArg D.rank eq).symm ▸ lt
      · exact Nat.lt_trans less lt
    have t₁ := on_shell i u t (shell i h)
    have t₂ := on_shell j v t (shell j l)
    refine (overlap a g compat i ri u t h t₁).trans ?_
    rw [overlap a g compat j rj v t l t₂]
    have same (w z : X.obj x) (r : (domain (D.index k) U V w).has t)
        (s : (domain (D.index k) U V z).has t) (q : w = z) :
        (a.atSec w).val t r = (a.atSec z).val t s := by subst z; rfl
    exact same _ _ t₁ t₂ e
  have same : i = j := Subtype.ext (((major i ri h).resolve_right lt).trans
      ((major j rj l).resolve_right lt).symm)
  subst j
  cases D.unique _ _ _ b e
  rfl

include compat in
theorem cell_right {x} (i : D.Cell) (r : D.rank i.val = k) (s : (D.src i).obj x)
    (t : (tube I Y).obj n) (h : (D.above V i).has t) (w : X.obj x) {z}
    (p : Paint a g w t z) (e : (D.map i).app s = w) : value g i s t h = z := by
  cases p with
  | old w t b => subst w; exact overlap a g compat i r s t h b
  | fresh j rj v t l => exact cells_agree a g compat i j r rj s v t h l e

include compat in
theorem Paint.single {x} {s : X.obj x} {t : (tube I Y).obj n} {z w}
    (p : Paint a g s t z) (q : Paint a g s t w) : z = w := by
  cases p with
  | old s t b =>
    cases q with
    | old => rfl
    | fresh i r u t h => exact (overlap a g compat i r u t h b).symm
  | fresh i r u t h => exact cell_right a g compat i r u t h _ q rfl

theorem Paint.vert {x} {s : X.obj x} {t : (tube I Y).obj n} {z}
    (p : Paint a g s t z) (f : Arrow m n) :
    Paint a g s ((tube I Y).act f t) ((T.obj x).act f z) := by
  cases p with
  | old s t b =>
    rw [← (a.atSec _).natural]
    exact .old _ _ _
  | fresh i r v t h =>
    have e : value g i v ((tube I Y).act f t) ((D.above V i).stable f h) =
        (T.obj x).act f (value g i v t h) :=
      Pasting.PartialMap.natural ((g i).val v trivial) f t h
    rw [← e]
    exact .fresh i r v _ _

theorem Paint.horiz {x y} {s : X.obj y} {t : (tube I Y).obj n} {z}
    (p : Paint a g s t z) (f : C.hom x y) :
    Paint a g (X.res f s) t ((T.act f).app z) := by
  cases p with
  | old s t b =>
    rw [← a.natural]
    exact .old _ _ _
  | fresh i r v t h =>
    rw [← (D.map i).natural]
    have e : value g i ((D.src i).res f v) t h = (T.act f).app (value g i v t h) :=
      Pasting.val_eq ((g i).natural f v trivial) t h
    rw [← e]
    exact .fresh i r _ _ _

theorem next (good : ∀ i, Exact T (D.side i) (full _)) :
    ∃ b : Family T (D.index (k+1)) U V, Agrees a b := by
  let F := fun i => local_extension a i (good i)
  let z i := Classical.choose (F i)
  have hz : ∀ i, Coherent a i (z i) := fun i => Classical.choose_spec (F i)
  let paint {x n} (s : X.obj x) (t : (tube I Y).obj n)
      (h : (domain (D.index (k+1)) U V s).has t) := Classical.choose (Paint.total a z s t h)
  have eq {x n} (s : X.obj x) (t : (tube I Y).obj n)
      (h : (domain (D.index (k+1)) U V s).has t) : Paint a z s t (paint s t h) :=
    Classical.choose_spec (Paint.total a z s t h)
  refine ⟨{atSec := fun s => ⟨paint s,?_⟩, natural := ?_},?_⟩
  · intro m n f t h
    exact Paint.single a z hz (eq _ _ ((domain _ _ _ _).stable f h)) (Paint.vert a z (eq _ _ h) f)
  · intro x y n f s t h
    exact Paint.single a z hz (eq _ _ (restricts (D.index (k+1)) U V f s t h)) (Paint.horiz a z (eq _ _ h) f)
  · intro x n s t h l
    exact Paint.single a z hz (.old s t h) (eq _ _ l)

end WeakUnits.Theta.Descent.Charts
