module
public import WeakUnits.ProperTest

@[expose] public section

/-! # The truncation adjunction on subpresheaves and squares -/
namespace WeakUnits.Theta.Site
variable {C D : Cat} {X : SetPre D} {K L : SetPre C} {A B : Part X}

def SetPre.pull (X : SetPre D) (F : Fun C D) : SetPre C where
  obj x := X.obj (F.obj x)
  res f := X.res (F.map f)
  ident s := by rw [F.ident,X.ident]
  comp f g s := by rw [F.comp,X.comp]

def Part.pull (A : Part X) (F : Fun C D) : Part (X.pull F) where
  has s := A.has s
  stable f _ := A.stable (F.map f)

theorem Below.pull (h : Below A B) (F : Fun C D) : Below (A.pull F) (B.pull F) :=
  fun _ e => h _ e

def NatMap.pull (p : NatMap K L) (F : Fun D C) : NatMap (K.pull F) (L.pull F) where
  app s := p.app s
  natural f := p.natural (F.map f)

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Reduction
open Site
variable {C D : Cat} {X : SetPre D} {K L : SetPre C} {A B : Part X} (H : Reduction C D)

def lowerLabel (a : Label (A.pull H.r) K) : Label A (K.pull H.i) where
  val s h := a.val _ (A.stable (H.counit _) h)
  natural := by
    intro x y f s h
    exact (a.congr _ _ (by
      change X.res (H.counit x) (X.res f s) = X.res (H.r.map (H.i.map f)) (X.res (H.counit y) s)
      rw [X.comp,X.comp,H.counit_natural])).trans (a.natural (H.i.map f) _ _)

def upperLabel (a : Label A (K.pull H.i)) : Label (A.pull H.r) K where
  val s h := K.res (H.projection _) (a.val s h)
  natural := by
    intro x y f s h
    change K.res (H.projection x) (a.val (X.res (H.r.map f) s) _) =
      K.res f (K.res (H.projection y) _)
    erw [a.natural (H.r.map f) s h]
    change K.res _ (K.res (H.i.map (H.r.map f)) _) = _
    erw [K.comp,K.comp,H.projection_natural]

theorem upper_lower (a : Label (A.pull H.r) K) : H.upperLabel (H.lowerLabel a) = a := by
  apply Label.ext
  intro x s h
  change K.res (H.projection x) (a.val (X.res (H.counit _) s) _) = _
  erw [← a.natural (H.projection x)]
  exact a.congr _ _ (by
    change X.res _ (X.res _ s) = s
    erw [X.comp,H.triangle_r,X.ident])

theorem lower_upper (a : Label A (K.pull H.i)) : H.lowerLabel (H.upperLabel a) = a := by
  apply Label.ext
  intro x s h
  change K.res (H.projection (H.i.obj x)) (a.val (X.res (H.counit x) s) _) = _
  erw [a.natural]
  change K.res _ (K.res (H.i.map (H.counit x)) (a.val s h)) = _
  erw [K.comp,H.triangle_i,K.ident]

theorem lifts {p : NatMap K L} (h : Below A B) :
    Lifts p (h.pull H.r) ↔ Lifts (p.pull H.i) h := by
  constructor
  · intro u a b e
    have c : (H.upperLabel a).post p = (H.upperLabel b).restr (h.pull H.r) := by
      apply Label.ext
      intro x s k
      exact (p.natural (H.projection x) _).trans
        (congrArg (L.res (H.projection x)) (Label.at_eq e s k))
    obtain ⟨w,g,t⟩ := u _ _ c
    refine ⟨H.lowerLabel w,?_,?_⟩
    · exact (congrArg H.lowerLabel g).trans (H.lower_upper a)
    exact (congrArg H.lowerLabel t).trans (H.lower_upper b)
  intro u a b e
  obtain ⟨w,g,t⟩ := u (H.lowerLabel a) (H.lowerLabel b) (congrArg H.lowerLabel e)
  refine ⟨H.upperLabel w,(congrArg H.upperLabel g).trans (H.upper_lower a),?_⟩
  have c : (H.upperLabel w).post p = H.upperLabel (w.post (p.pull H.i)) :=
    Label.ext fun _ _ => p.natural _ _
  exact c.trans ((congrArg H.upperLabel t).trans (H.upper_lower b))

theorem exact_iff {T : Pre C} (k : Below A B) : Exact T (A.pull H.r) (B.pull H.r) ↔ Exact (T.pull H.i) A B := by
  constructor
  · rintro ⟨h,u⟩
    exact ⟨k,fun i => (H.lifts k (p := test T i)).mp (u i)⟩
  rintro ⟨k,u⟩
  exact ⟨k.pull H.r,fun i => (H.lifts k (p := test T i)).mpr (u i)⟩

theorem retracts {T : Pre C} (h : LiftsRetracts T) : LiftsRetracts (T.pull H.i) :=
  fun {_ _ _ _ _} R {_ _ _} k => (H.lifts k (p := along T R)).mp (h R (k.pull H.r))

end WeakUnits.Theta.Reduction
