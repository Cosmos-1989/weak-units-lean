module
public import WeakUnits.FoldRegions

@[expose] public section

/-! # Evaluation detects equality of nested occurrence embeddings -/
namespace WeakUnits.Cutting.Book.Regions
open Words
variable {G C I J : Type} {M : Model G C} {K : Book M} {a : C}
    {b : I → C} {c : J → C} {m : (I → C) → C} {n : (J → C) → C}
    {d : I → (J → C) → C} {P : I → J → Prop}

theorem nested (U : K.Regions a b (fun _ => True) m) (V : K.Regions a c (fun _ => True) n)
    (W : ∀ i, K.Regions (b i) c (P i) (d i))
    (e : ∀ t : K.Samples c, n (first t) = m (fun i => d i (first t)) ∧
      n (last t) = m (fun i => d i (last t))) (i j) (h : P i j) (x) :
    V.name j trivial x = U.name i trivial ((W i).name j h x) := by
  apply K.detect
  intro v
  obtain ⟨t,rfl⟩ := V.onto v
  have g : V.join t = U.join (fun k => (W k).join t) := Pair.ext (e t).1 (e t).2
  refine (V.mark t j trivial x).trans ?_
  rw [g]
  exact ((W i).mark t j h x).symm.trans (U.mark (fun k => (W k).join t) i trivial _).symm

end WeakUnits.Cutting.Book.Regions

namespace WeakUnits.Interval
open Words Cutting Cutting.Book Theta Pasting
variable {G C : Type} {M : Model G C} {K : Book M} {A B : Category C} {n m : Nat}

namespace Chain
variable {p : Chain B n} {w : Fin n → C}

def Parallel (p : Chain B n) (w : Fin n → C) :=
  ∀ i, B.src (w i) = B.src (p.edge i) ∧ B.dst (w i) = B.dst (p.edge i)

theorem Parallel.realize (h : Parallel p w) :
    ∃ q : Chain B n, q.edge = w ∧ ∀ i hi, p.vertex i hi = q.vertex i hi := by
  let t : Spokes B n := ⟨p.vertex,w,fun i => (h i).1.trans (p.edge_src i),
    fun i => (h i).2.trans (p.edge_dst i)⟩
  exact ⟨t.build,funext t.build_edge,fun k a => (t.build_vertex k a).symm⟩

theorem Parallel.compose (h : Parallel p w) {f : Arrow m n} (u : Support.Ordinal.Active f) :
    p.all w = (p.res f).all (fun i => p.portion f i w) := by
  obtain ⟨q,rfl,e⟩ := h.realize
  have eq : (fun i => p.portion f i q.edge) = (q.res f).edge :=
    funext fun i => p.portion_eq e (fun j _ => rfl)
  rw [eq,p.all_eq q e,Chain.all_eq _ _ (fun i hi => e _ (f.bound i hi)),q.res_active u]

theorem parallel (T : Stack A B) (H : Attached K A) (v : K.Samples p.edge) :
    Parallel p (first v) ∧ Parallel p (last v) :=
  ⟨fun i => (T.left (H.graph.mp (v i).seq)).imp Eq.symm Eq.symm,fun i => (T.right (H.graph.mp (v i).seq)).imp Eq.symm Eq.symm⟩

theorem combine (T : Stack A B) (H : Attached K A)
    {q : Chain B m} {f : Arrow m n} (u : Support.Ordinal.Active f)
    (e : p.res f = q) (v : K.Samples p.edge) :
    p.all (first v) = q.all (fun i => p.portion f i (first v)) ∧
    p.all (last v) = q.all (fun i => p.portion f i (last v)) := by
  rw [← e]
  exact ⟨(parallel T H v).1.compose u,(parallel T H v).2.compose u⟩

end Chain
end WeakUnits.Interval
