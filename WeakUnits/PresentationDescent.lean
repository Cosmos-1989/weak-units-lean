module
public import WeakUnits.Presentation

@[expose] public section

/-!
# A lifting theorem for a single arrow

Use the punctured diagram with an extra terminal index. The added index
carries no chart. Its only purpose is to evaluate a family after relative
extension. No functorial choice of an initial factorization is required.
-/
namespace WeakUnits.Theta.Presentation
open Site Descent
open CutMaps (Thin)
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S)

def get : {i // Join.rim I i} → I.Obj
  | ⟨some i,_⟩ => i
  | ⟨none,h⟩ => False.elim h

theorem back (i : {i // Join.rim I i}) : i.val = some (get i) := by
  rcases i with ⟨_|_,p⟩
  · exact False.elim p
  rfl

def chart (i : I.Obj) : NatMap (yo (D.src i)) X where
  app f := X.res f (D.label i)
  natural f g := (X.comp f g _).symm

def charts (H : Collapse C S) : Charts A (Join.cone I) where
  live := Join.rim I
  rank i := Option.elim i 0 D.rank
  depth := D.depth
  bound := by
    rintro (_|i) h
    · exact False.elim h
    exact D.bound i
  order := by
    rintro (_|i) (_|j) h k l
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    exact (D.order i j l).imp_left (congrArg some)
  src i := yo (D.src (get i))
  map i := D.chart (get i)
  unique i := D.unique H (get i)
  refine := by
    intro i j l x f
    rw [back i,back j] at l
    obtain ⟨d,e⟩ := (D.refines (get i) (get j)).1 l
    refine ⟨C.mul f d,?_⟩
    exact (X.comp f d _).symm.trans (congrArg (X.res f) e)

theorem side (i : (D.charts H).Cell) :
    ((D.charts H).side i) = S.proper (D.src (get i)) := by
  apply Part.ext
  intro x f
  exact (D.boundary (get i) f).trans (S.proper_iff f).symm

theorem acyclic (c : Join.Conical I) {x} (s : X.obj x) :
    Acyclic (Join.cone I) (((D.charts H).index D.depth).allow s) := by
  by_cases h : A.has s
  · have eq : ((D.charts H).index D.depth).allow s = fun _ => True :=
      funext fun _ => propext ⟨fun _ => trivial,fun _ => .inl h⟩
    rw [eq]
    exact acyclic_id _
  have eq : ((D.charts H).index D.depth).allow s = Join.plus (D.through s) False := by
    funext i
    apply propext
    cases i with
    | none =>
      exact ⟨fun e => (e.resolve_left h).elim fun z _ => z,fun e => False.elim e⟩
    | some i =>
      exact ⟨fun e => (e.resolve_left h).elim fun _ v => v.2,
        fun e => .inr ⟨trivial,D.bound i,e⟩⟩
  rw [eq]
  exact Join.acyclic_cone _ (D.fibre H c s h)

include D H in
theorem exact {T : Pre C} (c : Join.Conical I) (fib : Injective T)
    (cyl : Cylinders T) (seg : S.Segal T) : Exact T A (full X) := by
  apply (D.charts H).descend none fib _ (D.acyclic H c)
  intro i
  rw [D.side H i]
  exact S.proper_parts cyl seg (D.nonglobe (get i))

end WeakUnits.Theta.Presentation
