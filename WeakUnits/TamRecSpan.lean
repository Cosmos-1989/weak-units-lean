module
public import WeakUnits.TamRecReflect

@[expose] public section

/-!
# The two comparisons H X → X and H X → D X

At positive depth we work with the recursive coverage marking, without
assuming any realization or completion result. The resulting category
is an intermediate category of diagrams with explicit tuple tests.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u
variable {n m k : Nat} {p : Shape n} {X Y Z : Space.{u} n} {f : Hom X Y}
    {U V : Space.{u} (n+1)}

theorem strong_set (h : Strong X) : IsSet X := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro ⟨m,p⟩ k l x s t
    exact ih (h.2.1 m) (p := p) x s t

theorem discrete_set (X : Space n) : IsSet (discrete X) := fun _ _ _ => rfl

theorem cls_bijective (h : IsSet X) (p : Shape n) :
    Function.Injective (cls X (p := p)) ∧ Function.Surjective (cls X (p := p)) := by
  constructor
  · intro x y e
    have edge : Components.Path (edges X p) x y := Quotient.exact e
    clear e
    induction edge with
    | step b =>
      obtain ⟨z,rfl,rfl⟩ := b
      exact h z _ _
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh
  · exact fun c => Quotient.exists_rep c

theorem iso_projection (h : IsSet X) : Iso (projection X) := by
  intro p k
  let deg := X.res (Op.ident p) (Delta.drop k)
  have vert (x : X.pt p k) : deg (atVertex X 0 x) = x := by
    unfold deg atVertex
    rw [X.comp,Op.id_comp]
    exact (h x _ (Delta.ident k)).trans (X.ident x)
  have ret (x : X.pt p 0) : atVertex X 0 (deg x) = x := by
    unfold deg atVertex
    rw [X.comp,Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0),X.ident]
  constructor
  · intro x y e
    exact (vert x).symm.trans
      ((congrArg deg ((cls_bijective h p).1 e)).trans (vert y))
  · intro y
    obtain ⟨x,rfl⟩ := (cls_bijective h p).2 y
    exact ⟨deg x,congrArg (cls X) (ret x)⟩

theorem iso_inclusion (h : Globular X) : Iso (inclusion X) :=
  fun _ _ => ⟨fun _ _ => Subtype.ext,fun y => ⟨⟨y,h y⟩,rfl⟩⟩

/-- Detect objectwise invertibility after applying the two functors. -/
theorem iso_H (h : Iso f) : Iso (mapH f) := by
  intro p k
  constructor
  · intro x y e
    exact Subtype.ext ((h _ _).1 (congrArg Subtype.val e))
  · intro y
    exact ⟨(mapH (inverse h)).app y,Subtype.ext (back h y.val)⟩

theorem iso_discrete (h : Iso f) : Iso (discreteMap f) := by
  intro p k
  have sec : Function.LeftInverse (pcMap (inverse h) p) (pcMap f p) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (cls X) (forth h x)
  refine ⟨sec.injective,fun y => ⟨pcMap (inverse h) p y,?_⟩⟩
  induction y using Quotient.inductionOn with
  | _ y => exact congrArg (cls Y) (back h y)

theorem D_inclusion (X : Space n) : Iso (mapD (inclusion X)) :=
  iso_discrete (iso_inclusion (globular_H X))

theorem iso_comp_right {g : Hom Y Z} (h : Iso (f.comp g)) (b : Iso g) : Iso f := by
  intro p k
  refine ⟨fun _ _ e => (h p k).1 (congrArg g.app e),?_⟩
  intro y
  obtain ⟨x,hx⟩ := (h p k).2 (g.app y)
  exact ⟨x,(b p k).1 hx⟩

theorem D_left (X : Space n) : Iso (mapD (left X)) := by
  have e : discreteMap (left X) = projection (D X) := by
    apply Hom.ext
    intro p k x
    have e : (projection (D X)).app (p := p) (k := k) x = cls (D X) (p := p) x :=
      projection_on_vertices (X := D X) (p := p) x
    rw [e]
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (cls (D X) (p := p)) (projection_on_vertices x)
  apply iso_comp_right (g := discreteMap (inclusion (D X))) _
    (iso_discrete (iso_inclusion (globular_D X)))
  unfold mapD
  erw [← discrete_comp,inclusion_natural,discrete_comp,e]
  exact iso_comp (D_inclusion X) (iso_projection (discrete_set _))

theorem set_target (X : Space n) : Iso (left (D X)) :=
  iso_projection (fun _ _ _ => Subtype.ext rfl)

theorem strong_iso (h : Iso f) (s : Strong X) : Strong Y :=
  strong_sum (Z := fun _ : Unit => X)
    ⟨fun _ => f,fun _ p k => (h p k).1,
      fun y => ⟨(),(inverse h).app y,back h y⟩,fun _ _ _ => rfl⟩ (fun _ => s)

theorem strong_tuple (s : Strong X) : TupleSegal X := by
  apply (detect_object X).mpr
  have h : IsSet (H X) := fun x a b => Subtype.ext (strong_set s x.val a b)
  exact strong_iso (iso_projection h)
    (strong_iso (iso_inverse (iso_inclusion (strong_globular s))) s)

/-- A set in the last variable has the full boundary lifting property. -/
theorem set_fills (h : IsSet X) : ∀ p, Fills X p := by
  intro p c l b
  obtain ⟨x,e⟩ := (iso_projection h p l).2 c
  refine ⟨x,e,?_⟩
  intro k d r
  apply (iso_projection h p k).1
  have u := (projection X).nat (Op.ident p) d x
  have v : (discrete X).res (Op.ident p) d c = c :=
    (discrete X).ident (p := p) (k := 0) c
  exact u.trans ((congrArg ((discrete X).res (Op.ident p) d) e).trans
    (v.trans (b.fixed d r).symm))

theorem set_condition (h : IsSet X) : FibreCondition X := by
  induction n with
  | zero => exact set_fills h
  | succ n ih =>
    intro m a
    apply ih
    intro p k l z s t
    exact Subtype.ext (h z.val s t)

namespace Split
variable {I : Type u} {Z : I → Space.{u} n} (S : Split Z X) (i : I)

theorem path_lift {x y : X.pt p 0} (q : Components.Path (edges X p) x y) :
    (∀ a, (S.inj i).app a = x → ∃ b, (S.inj i).app b = y ∧ cls (Z i) a = cls (Z i) b) ∧
    (∀ b, (S.inj i).app b = y → ∃ a, (S.inj i).app a = x ∧ cls (Z i) a = cls (Z i) b) := by
  induction q with
  | step h =>
    obtain ⟨z,rfl,rfl⟩ := h
    obtain ⟨j,z,rfl⟩ := S.cover z
    constructor
    · intro a e
      have f := e.trans ((S.inj j).nat _ _ z).symm
      cases S.separate _ _ f
      obtain rfl := S.mono _ _ _ f
      exact ⟨_,(S.inj i).nat _ (Delta.point 1) z,same_class z 0 1⟩
    · intro a e
      have f := e.trans ((S.inj j).nat _ _ z).symm
      cases S.separate _ _ f
      obtain rfl := S.mono _ _ _ f
      exact ⟨_,(S.inj i).nat _ (Delta.point 0) z,same_class z 0 1⟩
  | rev _ ih =>
    constructor
    · intro a e
      obtain ⟨x,h,g⟩ := ih.2 a e
      exact ⟨x,h,g.symm⟩
    · intro a e
      obtain ⟨x,h,g⟩ := ih.1 a e
      exact ⟨x,h,g.symm⟩
  | concat _ _ ih jh =>
    constructor
    · intro a e
      obtain ⟨x,h,g⟩ := ih.1 a e
      obtain ⟨z,t,v⟩ := jh.1 x h
      exact ⟨z,t,g.trans v⟩
    · intro a e
      obtain ⟨x,h,g⟩ := jh.2 a e
      obtain ⟨z,t,v⟩ := ih.2 x h
      exact ⟨z,t,v.trans g⟩

include S in
theorem fills (h : Fills X p) : Fills (Z i) p := by
  intro c l b
  let f := S.inj i
  let a : Boundary X p (pcMap f p c) l := {
    face d r := f.app (b.face d r)
    comm s d r := (f.nat _ s _).symm.trans (congrArg f.app (b.comm s d r))
    fixed d r := (congrArg (cls X) (f.nat _ (Delta.point 0) _).symm).trans
      (congrArg (pcMap f p) (b.fixed d r)) }
  obtain ⟨z,hz,hs⟩ := h _ _ a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep c
  have q : Components.Path (edges X p) (f.app x) (atVertex X 0 z) :=
    Quotient.exact hz.symm
  obtain ⟨y,hy,ey⟩ := (S.path_lift i q).1 x rfl
  obtain ⟨j,w,rfl⟩ := S.cover z
  have e := hy.trans ((S.inj j).nat _ _ w).symm
  cases S.separate _ _ e
  refine ⟨w,?_,?_⟩
  · exact (congrArg (cls (Z i)) (S.mono _ _ _ e).symm).trans ey.symm
  · intro k d r
    exact S.mono _ _ _ (((S.inj i).nat _ d w).trans (hs d r))

end Split

theorem globular_fills (g : Globular X) (h : ∀ p, Fills X p) : FibreCondition X := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro m a
    exact ih (fun z => (good_fibre z).mpr (g z.val))
      (fun p => (splitLayer g m).fills a (by
        intro c l b
        exact h (cons m p) c l ⟨b.face,b.comm,b.fixed⟩))

/-- A diagram with recursive Segal tests and zero-type bottom fibres. -/
def Model (X : Space n) : Prop := TupleSegal X ∧ FibreCondition X

theorem H_model (h : Model X) : Model (H X) :=
  ⟨(detect_object _).mpr (strong_iso (iso_inverse (D_inclusion X)) ((detect_object _).mp h.1)),
   globular_fills (globular_H X) (left_lifting X h.2)⟩

theorem strong_model (s : Strong X) : Model X :=
  ⟨strong_tuple s,set_condition (strong_set s)⟩

theorem comparison_span (h : Model X) :
    Model (H X) ∧ Strong (D X) ∧ Covers (inclusion X) ∧ Covers (left X) ∧
    (∀ p, Fills (H X) p) :=
  ⟨H_model h,(detect_object X).mp h.1,
   (detect_map _).mpr (iso_coverage (D_inclusion X)),
   (detect_map _).mpr (iso_coverage (D_left X)),left_lifting X h.2⟩

end WeakUnits.Tamsamani.Recursive
