import Init

/-! The moving frame of Lemma 2, in coordinates of M/B = A ⊕ W.
    Scalars may be any commutative ring. -/
namespace Plucker
open Lean.Grind
set_option autoImplicit false

abbrev Vec (K : Type) (n : Nat) := Fin n → K

variable {K : Type} [CommRing K] {a b c : Nat}
def addV (x y : Vec K a) : Vec K a := fun i => x i + y i
def scale (t : K) (x : Vec K a) : Vec K a := fun i => t * x i

structure Lin (K : Type) [CommRing K] (a b : Nat) where
  run : Vec K a → Vec K b
  add : ∀ x y, run (addV x y) = addV (run x) (run y)
  mul : ∀ t x, run (scale t x) = scale t (run x)

def Lin.comp (f : Lin K b c) (g : Lin K a b) : Lin K a c where
  run x := f.run (g.run x)
  add := by intros; rw [g.add, f.add]
  mul := by intros; rw [g.mul, f.mul]

structure Shape where
  V : Type
  E : Type
  src : E → V
  dst : E → V

variable {Q : Shape}
structure Rep (Q : Shape) (K : Type) [CommRing K] where
  dim : Q.V → Nat
  arr : ∀ e, Lin K (dim (Q.src e)) (dim (Q.dst e))

abbrev Cross (A W : Rep Q K) := ∀ e, Lin K (A.dim (Q.src e)) (W.dim (Q.dst e))
abbrev Family (A W : Rep Q K) := ∀ i, Lin K (A.dim i) (W.dim i)

def Hom {A W : Rep Q K} (f : Family A W) : Prop :=
  ∀ e x, (W.arr e).run ((f (Q.src e)).run x) = (f (Q.dst e)).run ((A.arr e).run x)

-- Surjectivity of the usual quiver coboundary, i.e. Ext¹(A,A) = 0.
def Rigid (A : Rep Q K) : Prop :=
  ∀ u : Cross A A, ∃ h : Family A A, ∀ e x,
    addV ((A.arr e).run ((h (Q.src e)).run x)) ((u e).run x) =
    (h (Q.dst e)).run ((A.arr e).run x)

def moving (h : Lin K a a) (t : K) (x : Vec K a) :=
  addV x (scale t (h.run x))

theorem moving_zero (h : Lin K a a) (x : Vec K a) :
    moving h 0 x = x := by
  funext i
  simp only [moving,addV,scale]
  grind

-- In a first-order chart the frame is invertible, and the lower block
-- after normalization is exactly t f.
theorem chart (h : Lin K a a) (f : Lin K a b) (t : K) (ht : t*t = 0)
    (x : Vec K a) :
    moving h t (moving h (-t) x) = x ∧
    scale t (f.run (moving h (-t) x)) = scale t (f.run x) := by
  unfold moving
  rw [h.add, h.mul, f.add, f.mul]
  constructor <;> funext i <;> simp only [addV,scale] <;> grind

variable {A W : Rep Q K}

def extension (beta : Cross W A) (e : Q.E)
    (x : Vec K (A.dim (Q.src e))) (y : Vec K (W.dim (Q.src e))) :=
  (addV ((A.arr e).run x) ((beta e).run y), (W.arr e).run y)

-- For every extension block and tangent component f obtain one h that
-- works at every arrow and for every scalar parameter simultaneously.
theorem liftFrame (rigid : Rigid A) (beta : Cross W A)
    (f : Family A W) (hf : Hom (A:=A) (W:=W) f) :
    ∃ h : Family A A, ∀ t : K, ∀ e x,
    extension (A:=A) (W:=W) beta e
        (moving (h (Q.src e)) t x) (scale t ((f (Q.src e)).run x)) =
      (moving (h (Q.dst e)) t ((A.arr e).run x),
       scale t ((f (Q.dst e)).run ((A.arr e).run x))) := by
  obtain ⟨h,hh⟩ := rigid (fun e => (beta e).comp (f (Q.src e)))
  refine ⟨h, ?_⟩
  intro t e x
  simp only [extension, moving, Lin.add, Lin.mul, hf e x, ← hh e x, Lin.comp]
  apply Prod.ext
  · funext i
    simp only [addV,scale]
    grind
  · rfl


-- Formal arcs, coefficient by coefficient over K[[t]]. No convergence
-- assumption. A frame is split by recovering its input from the top row.
abbrev Series (K : Type) (n : Nat) := Nat → Vec K n

def top (h : Lin K a a) (v : Series K a) : Series K a
  | 0 => v 0
  | n+1 => addV (v (n+1)) (h.run (v n))

def recover (h : Lin K a a) (w : Series K a) : Series K a
  | 0 => w 0
  | n+1 => fun i => w (n+1) i - h.run (recover h w n) i

theorem retraction (h : Lin K a a) (v : Series K a) :
    recover h (top h v) = v ∧ top h (recover h v) = v := by
  constructor
  · funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [recover,ih,top]
      funext i
      simp only [addV]
      grind
  · funext n
    cases n with
    | zero => rfl
    | succ n =>
      rw [top,recover]
      funext i
      simp only [addV]
      grind

def bottom (f : Lin K a b) (v : Series K a) : Series K b
  | 0 => fun _ => 0
  | n+1 => f.run (v n)

def graph (h : Lin K a a) (f : Lin K a b) (v : Series K a) :=
  bottom f (recover h v)

theorem derivative (h : Lin K a a) (f : Lin K a b) (v : Series K a) :
    graph h f v 0 = (fun _ => 0) ∧ graph h f v 1 = f.run (v 0) := ⟨rfl,rfl⟩

theorem linZero (g : Lin K a b) : g.run (fun _ => 0) = (fun _ => 0) := by
  have h := g.mul 0 (fun _ => 0)
  have z (x : Vec K a) : scale 0 x = (fun _ => 0) := by
    funext i
    simp only [scale]
    grind
  rw [z] at h
  rw [h]
  funext i
  simp only [scale]
  grind

-- A formal graph is invariant at every order, not only modulo t².
theorem arc (rigid : Rigid A) (beta : Cross W A)
    (f : Family A W) (hf : Hom (A:=A) (W:=W) f) :
    ∃ h : Family A A, ∀ e (v : Series K (A.dim (Q.src e))),
      let y := graph (h (Q.src e)) (f (Q.src e)) v
      let z := fun n => addV ((A.arr e).run (v n)) ((beta e).run (y n))
      (fun n => (W.arr e).run (y n)) = graph (h (Q.dst e)) (f (Q.dst e)) z := by
  obtain ⟨h,hh⟩ := rigid (fun e => (beta e).comp (f (Q.src e)))
  refine ⟨h, ?_⟩
  intro e v y z
  let x := recover (h (Q.src e)) v
  let ax := fun n => (A.arr e).run (x n)
  have hx : top (h (Q.src e)) x = v := (retraction _ v).2
  have hz : z = top (h (Q.dst e)) ax := by
    funext n
    change addV _ ((beta e).run (bottom (f (Q.src e)) x n)) = _
    rw [← congrFun hx n]
    cases n with
    | zero =>
      rw [bottom,linZero,top,top]
      funext i
      simp only [ax,addV]
      grind
    | succ n =>
      rw [bottom,top,top,Lin.add]
      simp only [ax,← hh e (x n),Lin.comp]
      funext i
      simp only [addV]
      grind
  rw [hz,graph,(retraction _ ax).1]
  funext n
  cases n with
  | zero => exact linZero _
  | succ n => exact hf e (x n)
end Plucker
