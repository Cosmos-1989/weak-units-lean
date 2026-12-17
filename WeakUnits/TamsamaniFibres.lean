module
public import WeakUnits.Tamsamani

@[expose] public section

/-!
# The recursive fibre formula

An actual tuple of object vertices cut out by strict equalities defines the
inner diagram E_m. In each multidegree, the middle space H is the disjoint
union over tuples of the inner H. Space-direction edges never change the
tuple. This gives the corresponding coproduct formula for D, without
passing to components before imposing the boundary.
-/

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v

variable {n m k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)} {Y : Space.{v} (n+1)}

abbrev cons (m : Nat) (p : Shape n) : Shape (n+1) := (m,p)

abbrev join {m r : Nat} (a : Delta m r) (b : Op p q) : Op (cons m p) (cons r q) := (a,b)

abbrev Tuple (X : Space (n+1)) (m : Nat) := Fin (m+1) → X.pt (cons 0 (zero n)) 0

/-- A tuple is taken at the zero inner multi-index, including spatial degree zero. -/
def tuple (X : Space (n+1)) (x : X.pt (cons m p) k) : Tuple X m :=
  fun i => X.res (join (Delta.point i) (Op.first p)) (Delta.point 0) x

/-- All outer vertex restrictions are constant at the prescribed vertices. -/
def Over (X : Space (n+1)) (a : Tuple X m) (x : X.pt (cons m p) k) : Prop :=
  ∀ i, X.res (join (Delta.point i) (Op.ident p)) (Delta.ident k) x =
    X.res (join (Delta.ident 0) (Op.drop p)) (Delta.drop k) (a i)

variable {a : Tuple X m} {x : X.pt (cons m p) k}

theorem over_of_good (h : Good X x) : Over X (tuple X x) x := by
  intro i
  unfold tuple
  rw [X.comp]
  apply h; exact ⟨rfl,Or.inl rfl⟩

theorem Over.restrict (h : Over X a x) (i : Fin (m+1)) (b : Op q p) (s : Delta l k) :
    X.res (join (Delta.point i) b) s x =
      X.res (join (Delta.ident 0) (Op.drop q)) (Delta.drop l) (a i) := by
  have r := congrArg (fun y => X.res (join (Delta.ident 0) b) s y) (h i)
  simp only [X.comp, Delta.comp_id, Delta.comp_drop] at r
  change X.res (join (Delta.point i) (Op.comp b (Op.ident p))) s x =
    X.res (join (Delta.ident 0) (Op.comp b (Op.drop p))) (Delta.drop l) (a i) at r
  rw [Op.comp_id,Op.comp_drop] at r
  exact r

theorem Over.unique (h : Over X a x) : tuple X x = a := by
  funext i
  have eq := h.restrict i (Op.first p) (Delta.point 0)
  have z : Op.drop (zero n) = Op.ident (zero n) := (Op.to_zero _).symm
  have e : Delta.drop 0 = Delta.ident 0 := (Delta.to_zero _).symm
  rw [z,e] at eq
  exact eq.trans (X.ident (a i))

theorem Over.res (h : Over X a x) (b : Op q p) (s : Delta l k) :
    Over X a (X.res (join (Delta.ident m) b) s x) := by
  intro i
  rw [X.comp]
  change X.res (join (Delta.point i) (Op.comp (Op.ident q) b)) s x = _
  rw [Op.id_comp]
  exact h.restrict i b s

/-- The strict fibre of the vertex map at the tuple of constant sections. -/
def fibre (X : Space (n+1)) (a : Tuple X m) : Space n where
  pt p k := {x : X.pt (cons m p) k // Over X a x}
  res b s x := ⟨_,Over.res x.property b s⟩
  ident x := Subtype.ext (X.ident x.val)
  comp b c s t x := Subtype.ext (X.comp (join (Delta.ident m) b)
    (join (Delta.ident m) c) s t x.val)

theorem good_fibre (z : (fibre X a).pt p k) :
    Good (fibre X a) z ↔ Good X z.val := by
  constructor
  · intro h q l b c e s t
    obtain ⟨d,r⟩ := q
    obtain ⟨b,f⟩ := b
    obtain ⟨c,g⟩ := c
    change b = c ∧ (d = 0 ∨ Op.Agree f g) at e
    obtain ⟨rfl,w | w⟩ := e
    · subst d
      rw [Delta.from_zero b]
      exact (Over.restrict z.property _ f s).trans (Over.restrict z.property _ g t).symm
    · have hh := congrArg Subtype.val (h f g w s t)
      change X.res (join (Delta.ident m) f) s z.val =
        X.res (join (Delta.ident m) g) t z.val at hh
      have ee := congrArg (X.res (join b (Op.ident r)) (Delta.ident l)) hh
      rw [X.comp,X.comp] at ee
      change X.res (join b (Op.comp (Op.ident r) f)) s z.val =
        X.res (join b (Op.comp (Op.ident r) g)) t z.val at ee
      rw [Op.id_comp,Op.id_comp] at ee
      exact ee
  · intro h q l b c e s t
    exact Subtype.ext (h (join (Delta.ident m) b) (join (Delta.ident m) c)
      ⟨rfl,Or.inr e⟩ s t)

/-- Assembly of inner H-simplices. -/
def assemble (a : Tuple X m) (t : (H (fibre X a)).pt p k) : (H X).pt (cons m p) k :=
  ⟨t.val.val,(good_fibre t.val).mp t.property⟩

/-- Strict decomposition into a tuple and an inner H-simplex. -/
def unpack (X : Space (n+1)) (t : (H X).pt (cons m p) k) :
    Σ a : Tuple X m, (H (fibre X a)).pt p k :=
  ⟨tuple X t.val,⟨⟨_,over_of_good t.property⟩,(good_fibre _).mpr t.property⟩⟩

def packH (X : Space (n+1)) (s : Σ a : Tuple X m, (H (fibre X a)).pt p k) :
    (H X).pt (cons m p) k := assemble s.1 s.2

theorem unpack_assemble (t : (H (fibre X a)).pt p k) :
    unpack X (assemble a t) = ⟨a,t⟩ := by
  obtain ⟨⟨x,h⟩,hg⟩ := t
  have e := Over.unique h
  subst a
  rfl

theorem H_coproduct (X : Space (n+1)) (m : Nat) (p : Shape n) (k : Nat) :
    Function.LeftInverse (packH X (m := m) (p := p) (k := k)) (unpack X) ∧
    Function.RightInverse (packH X (m := m) (p := p) (k := k)) (unpack X) :=
  ⟨fun _ => rfl, fun t => unpack_assemble t.2⟩

end WeakUnits.Tamsamani

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v
variable {n m r k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)} {Y : Space.{v} (n+1)} {a : Tuple X m}

/-- Restrict the outer tuple, then take the corresponding map of inner fibres. -/
def fibreMap (X : Space (n+1)) (a : Tuple X m) (d : Delta r m) :
    Hom (fibre X a) (fibre X (a ∘ d.app)) where
  app := fun {p k} x => ⟨X.res (join d (Op.ident p)) (Delta.ident k) x.val,by
    intro i
    rw [X.comp]
    change X.res (join (Delta.point (d.app i)) (Op.comp (Op.ident p) (Op.ident p)))
      (Delta.ident k) x.val = _
    rw [Op.id_comp]
    exact x.property (d.app i)⟩
  nat := by
    intro p q k l b s x
    apply Subtype.ext
    change X.res (join d (Op.ident p)) (Delta.ident k)
      (X.res (join (Delta.ident m) b) s x.val) =
      X.res (join (Delta.ident r) b) s
        (X.res (join d (Op.ident q)) (Delta.ident l) x.val)
    rw [X.comp,X.comp]
    change X.res (join d (Op.comp (Op.ident p) b)) s x.val =
      X.res (join d (Op.comp b (Op.ident q))) s x.val
    rw [Op.id_comp,Op.comp_id]

def fibreNat (f : Hom X Y) (a : Tuple X m) :
    Hom (fibre X a) (fibre Y (fun i => f.app (a i))) where
  app := fun {p k} x => ⟨f.app x.val,by
    intro i
    rw [← f.nat,← f.nat,x.property i]⟩
  nat b s x := Subtype.ext (f.nat _ _ _)

theorem assemble_natural (f : Hom X Y) (t : (H (fibre X a)).pt p k) :
    (mapH f).app (assemble a t) =
      assemble (fun i => f.app (a i)) ((mapH (fibreNat f a)).app t) := rfl

theorem assemble_res (d : Delta r m) (b : Op q p) (s : Delta l k)
    (t : (H (fibre X a)).pt p k) :
    (H X).res (join d b) s (assemble a t) =
      assemble (a ∘ d.app) ((mapH (fibreMap X a d)).app ((H (fibre X a)).res b s t)) := by
  apply Subtype.ext
  change X.res (join d b) s t.val.val =
    X.res (join d (Op.ident q)) (Delta.ident l)
      (X.res (join (Delta.ident m) b) s t.val.val)
  rw [X.comp]
  change _ = X.res (join d (Op.comp (Op.ident q) b)) s t.val.val
  rw [Op.id_comp]

theorem assemble_vertex (i : Fin (k+1)) (z : (H (fibre X a)).pt p k) :
    atVertex (H X) i (assemble a z) =
      assemble a (atVertex (H (fibre X a)) i z) := rfl

def packDAt (a : Tuple X m) (p : Shape n) :
    Pc (H (fibre X a)) p → Pc (H X) (cons m p) :=
  Quotient.lift (fun t => cls (H X) (assemble a t)) (by
    intro x y e
    apply Quotient.sound
    apply Path.map (assemble a) _ e
    rintro _ _ ⟨t,rfl,rfl⟩
    exact ⟨assemble a t,rfl,rfl⟩)

def splitClass (X : Space (n+1)) (z : (H X).pt (cons m p) 0) :
    Σ a : Tuple X m, Pc (H (fibre X a)) p :=
  ⟨(unpack X z).1,cls _ (unpack X z).2⟩

theorem split_assemble (t : (H (fibre X a)).pt p 0) :
    splitClass X (assemble a t) = ⟨a,cls (H (fibre X a)) t⟩ := by
  unfold splitClass
  rw [unpack_assemble]

theorem split_edge (x y : (H X).pt (cons m p) 0)
    (h : (edges (H X) (cons m p)).edge x y) : splitClass X x = splitClass X y := by
  obtain ⟨t,rfl,rfl⟩ := h
  have cover : ∃ w, packH X w = t := ⟨unpack X t,rfl⟩
  obtain ⟨⟨a,z⟩,e⟩ := cover
  change assemble a z = t at e
  subst t
  rw [assemble_vertex,assemble_vertex,split_assemble,split_assemble]
  exact congrArg (Sigma.mk a) (same_class z 0 1)

def unpackD (X : Space (n+1)) (m : Nat) (p : Shape n) :
    Pc (H X) (cons m p) → Σ a : Tuple X m, Pc (H (fibre X a)) p :=
  Quotient.lift (splitClass X) (by
    intro x y e
    change Path _ _ _ at e
    induction e with
    | step h => exact split_edge _ _ h
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh)

def packD (X : Space (n+1)) (m : Nat) (p : Shape n)
    (s : Σ a : Tuple X m, Pc (H (fibre X a)) p) : Pc (H X) (cons m p) :=
  packDAt s.1 p s.2

/-- The two maps implementing the recursive D formula are inverse. -/
theorem D_coproduct (X : Space (n+1)) (m : Nat) (p : Shape n) :
    Function.LeftInverse (packD X m p) (unpackD X m p) ∧
    Function.RightInverse (packD X m p) (unpackD X m p) := by
  constructor
  · intro z
    induction z using Quotient.inductionOn with | _ => rfl
  · rintro ⟨a,z⟩
    induction z using Quotient.inductionOn with
    | _ t => exact split_assemble t

theorem packD_natural (f : Hom X Y) (t : Pc (H (fibre X a)) p) :
    (mapD f).app (p := cons m p) (k := 0) (packDAt a p t) =
      packDAt (fun i => f.app (a i)) p ((mapD (fibreNat f a)).app (p := p) (k := 0) t) := by
  induction t using Quotient.inductionOn with | _ => rfl

theorem packD_res (d : Delta r m) (b : Op q p) (t : Pc (H (fibre X a)) p) :
    pcRes (H X) (join d b) (packDAt a p t) =
      packDAt (a ∘ d.app) q ((mapD (fibreMap X a d)).app (p := q) (k := 0)
        (pcRes (H (fibre X a)) b t)) := by
  induction t using Quotient.inductionOn with
  | _ t => exact congrArg (cls _) (assemble_res d b (Delta.ident 0) t)

theorem left_assemble (z : (H (fibre X a)).pt p k) :
    (left X).app (assemble a z) = packDAt a p ((left (fibre X a)).app z) := rfl

end WeakUnits.Tamsamani
