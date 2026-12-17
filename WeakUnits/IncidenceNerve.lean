module
public import WeakUnits.PreserveThree
public import WeakUnits.WalkComputad

@[expose] public section

/-! # Labels with objects retained at every vertex

Object indices matter in particular on the empty path. The legality
of a composite includes existence of all its intermediate vertices.
-/
namespace WeakUnits.Interval.Enriched
open Rewriting Theta
variable {S : Cat} {A : Enriched S} {E : Type} {G : Incidence E}

structure Boundary (A : Enriched S) (G : Incidence E) where
  word : ∀ {x}, A.hom.obj x → List E
  unit : ∀ {x} o, word (A.unit (x := x) o) = []
  mul : ∀ {x} (a b : A.hom.obj x), A.dst a = A.src b →
    word (A.mul a b) = word a ++ word b
  restrict : ∀ {x y} (f : S.hom x y) (a : A.hom.obj y) i j,
    G.Walk i (word (A.hom.res f a)) j ↔ G.Walk i (word a) j

namespace Boundary
variable (L : Boundary A G) {X Y Z : Shape S} {x : S.Obj}

structure Based (X : Shape S) where
  data : A.Panel X
  vertex : ∀ k, k ≤ X.len → G.Obj
  legal : ∀ i : Fin X.len, G.Walk (vertex i.val (Nat.le_of_lt i.isLt)) (L.word (data.col i))
    (vertex (i.val+1) i.isLt)

namespace Based
variable {L} (p : L.Based X)

theorem ext {p q : L.Based X} (e : p.data = q.data)
    (g : ∀ i hi, p.vertex i hi = q.vertex i hi) : p = q := by
  cases p; cases q
  cases e
  cases funext fun i => funext (g i)
  rfl

theorem walk (f : Pick x X) (i j a b) :
    G.Walk (p.vertex i (Nat.le_trans a b)) (L.word ((p.data.along f).part i j a b))
      (p.vertex j b) := by
  induction a with
  | refl =>
    rw [Chain.vertices]
    change G.Walk _ (L.word (A.unit _)) _
    erw [L.unit]
    exact .nil _
  | @step j a ih =>
    have h := (p.data.along f).join i j (j+1) a (Nat.le_succ _) b
    rw [← h.2]
    change G.Walk _ (L.word (A.mul _ ((p.data.along f).edge ⟨j,b⟩))) _
    erw [L.mul _ _ h.1]
    refine (ih (Nat.le_of_lt b)).append ?_
    change G.Walk _ (L.word ((p.data.along f).edge ⟨j,b⟩)) _
    rw [Panel.edge]
    exact (L.restrict _ _ _ _).mpr (p.legal ⟨j,b⟩)

noncomputable def res (f : Hom X Y) (q : L.Based Y) : L.Based X where
  data := q.data.res f
  vertex i h := q.vertex _ (f.outer.bound i h)
  legal i := q.walk (A.pick f i) _ _ _ _

theorem same {p q : L.Based X} (e : p.data = q.data) (i hi)
    (g : p.vertex i hi = q.vertex i hi) : p = q := by
  apply ext e
  intro j hj
  let v : Pick S.pt X := fun _ => Classical.choice (A.connected _ _)
  rcases Nat.le_total i j with l|l
  · have t := p.walk v i j l hj
    rw [g,e] at t
    exact t.dst_eq (q.walk v _ _ _ _)
  have t := p.walk v j i l hi
  rw [g,e] at t
  exact t.src_eq (q.walk v _ _ _ _)

theorem ident (p : L.Based X) : p.res (Theta.unit X) = p :=
  ext (Panel.ident p.data) (fun _ _ => rfl)

theorem comp (f : Hom X Y) (g : Hom Y Z) (p : L.Based Z) :
    (p.res g).res f = p.res (Theta.mul f g) :=
  ext (Panel.comp f g p.data) (fun _ _ => rfl)

end Based

noncomputable def nerve : Site.SetPre (wreath S) where
  obj := L.Based
  res := Based.res
  ident := Based.ident
  comp := Based.comp

end Boundary
end WeakUnits.Interval.Enriched
