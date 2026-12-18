module
public import WeakUnits.FibreLifting

@[expose] public section

/-! # Relative triviality tested on a prescribed set of vertices -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Lifting
open Track
variable {p : Map X Y} {q : Map Y Z} {i : Below U V}

def Good (P : Y.obj 0 → Prop) (b : PartialMap V Y) :=
  ∀ (x : K.obj 0) h, P (b.val x h)

def Qualified (p : Map X Y) (P : Y.obj 0 → Prop) :=
  ∀ {K : Simp} {U V : Sub K} (i : Below U V) (b : PartialMap V Y), Good P b → Square p i b

def allowed (P : Y.obj 0 → Prop) : Sub Y where
  has y := ∀ u : Arrow 0 _, P (Y.act u y)
  stable f y h u := (congrArg P (Y.comp u f y)).mpr (h _)

def restricted (p : Map X Y) (P : Y.obj 0 → Prop) : Sub X where
  has t := (allowed P).has (p.app t)
  stable f x h := (congrArg (allowed P).has (p.natural f x)).mpr ((allowed P).stable f h)

def within (p : Map X Y) (P : Y.obj 0 → Prop) :
    Map (restricted p P).toSimp (allowed P).toSimp where
  app x := ⟨p.app x.val,x.property⟩
  natural _ _ := Subtype.ext (p.natural _ _)

theorem from_boundary {P : Y.obj 0 → Prop}
    (c : ∀ n (b : PartialMap (full (simplex n)) Y),
      Good P b → Square p (Skeleta.attachBoundary n) b) : Qualified p P := by
  have h : TrivialFibration (within p P) := by
    apply Skeleta.trivial_iff.mpr
    intro n a b e
    have u : Good P (b.post (allowed P).incl) :=
      fun x h => (congrArg P (Y.ident _)).mp ((b.val x h).property (Arrow.ident 0))
    obtain ⟨r,l,k⟩ := c n _ u (a.post (restricted p P).incl)
      (PartialMap.ext fun x h => congrArg Subtype.val (val_eq e x h))
    have ok {m} (x : Arrow m n) (g) : (restricted p P).has (r.val x g) :=
      (congrArg (allowed P).has (val_eq k x g)).mpr (b.val x g).property
    exact ⟨⟨fun x g => ⟨r.val x g,ok x g⟩,fun u x g => Subtype.ext (r.natural u x g)⟩,
      PartialMap.ext fun x g => Subtype.ext (val_eq l x g),
      PartialMap.ext fun x g => Subtype.ext (val_eq k x g)⟩
  intro K U V i b g a e
  have ok {m} (x : K.obj m) (v : V.has x) : (allowed P).has (b.val x v) :=
    fun u => (congrArg P (b.natural u x v)).mp (g _ _)
  let c : PartialMap V (allowed P).toSimp :=
    ⟨fun x v => ⟨_,ok x v⟩,fun u x v => Subtype.ext (b.natural u x v)⟩
  let d : PartialMap U (restricted p P).toSimp :=
    ⟨fun x v => ⟨a.val x v,(congrArg (allowed P).has (val_eq e x v)).mpr (ok _ _)⟩,
      fun u x v => Subtype.ext (a.natural u x v)⟩
  obtain ⟨r,l,t⟩ := h i d c (PartialMap.ext fun x v => Subtype.ext (val_eq e x v))
  exact ⟨r.post (restricted p P).incl,PartialMap.ext fun x v => congrArg Subtype.val (val_eq l x v),
    PartialMap.ext fun x v => congrArg Subtype.val (val_eq t x v)⟩

theorem by_base {P : Z.obj 0 → Prop} (k : KanFibration p) (h : KanFibration q)
    (c : ∀ n (z : Z.obj 0), P z → ∀ b : PartialMap (full (simplex n)) Y,
       (∀ {m} (u : Arrow m n), q.app (b.val u trivial) = Z.constant z m) →
       Square p (Skeleta.attachBoundary n) b) :
    Qualified p (fun y => P (q.app y)) := by
  apply from_boundary
  intro n b g
  apply slide k h (deform (b.post q)) rfl
  intro v r
  apply c n ((b.post q).val (Arrow.pick 0) trivial) (g _ _)
  intro m u
  exact (val_eq r u trivial).trans ((b.post q).natural (Arrow.drop m) (Arrow.pick 0) trivial)

end Lifting
end WeakUnits.Pasting
