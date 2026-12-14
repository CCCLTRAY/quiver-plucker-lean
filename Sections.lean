import Weights
import Tangent

/-! Numerical consequences of the Koszul spectral sequence.
Columns are indexed by p ≥ 0 (geometric column -p).
These are explicit inputs, not instances of a sheaf cohomology library. -/
namespace Plucker
set_option autoImplicit false

structure Pages where
  E : Nat → Nat → Nat → Nat
  width : Nat
  time : Nat
  H : Nat → Nat
  restrictionRank : Nat
  -- Page zero in this array is E₁.
  subquotient : ∀ r p q, E (r+1) p q ≤ E r p q
  convergence : ∀ n, H n =
    E time 0 n + ((List.range width).map (fun i => E time (i+1) (i+1+n))).sum
  edge : restrictionRank = E time 0 0

-- The geometric inputs from Borel-Weil and the decomposition into
-- nonsingular shifted weights (Cauchy, Littlewood-Richardson, BWB, Künneth).
structure Weights (S : Pages) : Prop where
  ambient : ∀ n, 0 < n → S.E 0 0 n = 0
  summands : ∀ p q, 0 < p → 0 < S.E 0 p q →
    ∃ (es : Edges) (ws : List Weight),
      (∀ e ∈ es, e.1 < e.2 ∧ e.2 < ws.length) ∧ Matches es 0 ws ∧
      es.length = p ∧ total degree (ws.map Weight.block) = q

variable {S : Pages}

theorem forbidden (w : Weights S) {p q : Nat} (pos : 0 < p) (ge : p ≤ q) :
    S.E 0 p q = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨es,ws,order,f,ho,hd⟩ := w.summands p q pos (by omega)
  have := bottVanishing es ws order f (by omega)
  omega

theorem persists (S : Pages) (p q : Nat) (h : S.E 0 p q = 0) (r : Nat) :
    S.E r p q = 0 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have := S.subquotient r p q
    omega

theorem concentrate (w : Weights S) (n : Nat) : S.H n = S.E S.time 0 n := by
  have tail (l : List Nat) :
      (l.map (fun i => S.E S.time (i+1) (i+1+n))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      rw [persists S (i+1) (i+1+n) (forbidden w (by omega) (by omega))]
  rw [S.convergence,tail,Nat.add_zero]

-- Finite-dimensional rank formulation of the conclusion of Theorem 1.
theorem sections (w : Weights S) :
    S.restrictionRank = S.H 0 ∧ ∀ n, 0 < n → S.H n = 0 := by
  constructor
  · rw [concentrate w,S.edge]
  · intro n hn
    rw [concentrate w]
    exact persists S _ _ (w.ambient n hn) _

#print axioms liftFrame
#print axioms chart
#print axioms retraction
#print axioms derivative
#print axioms arc
#print axioms summandArc
#print axioms tangent
#print axioms localBound
#print axioms strict
#print axioms cutBound
#print axioms bottVanishing
#print axioms sections
end Plucker
