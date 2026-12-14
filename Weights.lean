import Bott
namespace Plucker
set_option autoImplicit false

-- With zero padding, the shifts are A_r and -B_c in the manuscript.
def shift (lo : Int) : List Nat → List Int
  | [] => []
  | n :: ns => (lo + ns.length + n) :: shift lo ns

@[simp] theorem shiftLength (lo : Int) (ns : List Nat) :
    (shift lo ns).length = ns.length := by
  induction ns <;> simp [shift, *]

@[simp] theorem shiftSize (lo : Int) (ns : List Nat) :
    boxes lo (shift lo ns) = ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns h =>
    simp only [shift,boxes,shiftLength,h,List.sum_cons]
    omega

private theorem rangeShift {lo x : Int} {ns : List Nat} (hx : x ∈ shift lo ns) :
    ∃ n ∈ ns, lo ≤ x ∧ x < lo + ns.length + n := by
  induction ns with
  | nil => simp [shift] at hx
  | cons n ns h =>
    rw [shift,List.mem_cons] at hx
    rw [List.length_cons]
    rcases hx with rfl | hx
    · exact ⟨n,by simp,by omega,by omega⟩
    · obtain ⟨m,hm,o,p⟩ := h hx
      exact ⟨m,by simp [hm],o,by omega⟩

theorem descending (lo : Int) (ns : List Nat) (ord : ns.Pairwise (· ≥ ·)) :
    (shift lo ns).Pairwise (· > ·) := by
  induction ns with
  | nil => simp [shift]
  | cons n ns h =>
    obtain ⟨j,k⟩ := List.pairwise_cons.mp ord
    rw [shift,List.pairwise_cons]
    refine ⟨?_,h k⟩
    intro y hy
    obtain ⟨m,hm,o,p⟩ := rangeShift hy
    have := j m hm
    omega

structure Weight where
  lam : List Nat
  mu : List Nat
  twist : Nat
  left : lam.Pairwise (· ≥ ·)
  right : mu.Pairwise (· ≥ ·)
  rowCap : ∀ n ∈ lam, n ≤ mu.length
  colCap : ∀ n ∈ mu, n ≤ lam.length
  regular : Regular (shift (1 - (lam.length : Int) - twist) lam)
    (shift (-(mu.length : Int)) mu)

def Weight.block (w : Weight) : Block where
  a := shift (1 - (w.lam.length : Int) - w.twist) w.lam
  b := shift (-(w.mu.length : Int)) w.mu
  m := w.twist
  decA := descending _ _ w.left
  decB := descending _ _ w.right
  floorA := by
    intro x hx
    obtain ⟨n,hn,a,b⟩ := rangeShift hx
    simpa using a
  ceilA := by
    intro x hx
    obtain ⟨n,hn,a,b⟩ := rangeShift hx
    have := w.rowCap n hn
    rw [shiftLength]
    omega
  floorB := by
    intro x hx
    obtain ⟨n,hn,a,b⟩ := rangeShift hx
    simpa using a
  ceilB := by
    intro x hx
    obtain ⟨n,hn,a,b⟩ := rangeShift hx
    have := w.colCap n hn
    rw [shiftLength]
    omega
  nonsingular := w.regular

@[simp] theorem outSize (w : Weight) : outgoing w.block = w.lam.sum := by
  simp [outgoing,Weight.block]
@[simp] theorem inSize (w : Weight) : incoming w.block = w.mu.sum := by
  simp [incoming,Weight.block]

theorem inversions (w : Weight) :
    degree w.block ≤ w.lam.sum ∧ degree w.block ≤ w.mu.sum := by
  simpa using localBound w.block



-- Repeat an arrow p_α times. Its endpoints are numbered topologically.
abbrev Edges := List (Nat × Nat)
def crossing (es : Edges) (i : Nat) :=
  es.countP (fun e => decide (e.1 < i ∧ i ≤ e.2))
def exits (es : Edges) (i : Nat) := es.countP (fun e => decide (e.1 = i))
def enters (es : Edges) (i : Nat) := es.countP (fun e => decide (e.2 = i))
def future (es : Edges) (i : Nat) := es.countP (fun e => decide (i ≤ e.1))

private theorem balance (es : Edges) (i : Nat) (h : ∀ e ∈ es, e.1 < e.2) :
    enters es i ≤ crossing es i ∧
    crossing es (i+1) + enters es i = crossing es i + exits es i ∧
    future es i = exits es i + future es (i+1) := by
  induction es with
  | nil => simp [crossing,enters,exits,future]
  | cons e es ih =>
    have he := h e (by simp)
    have k := ih (fun a ha => h a (by simp [ha]))
    simp only [crossing,exits,enters,future,List.countP_cons,decide_eq_true_eq] at k ⊢
    grind

def Matches (es : Edges) : Nat → List Weight → Prop
  | _, [] => True
  | i, w :: ws => w.lam.sum = exits es i ∧ w.mu.sum = enters es i ∧ Matches es (i+1) ws

theorem sweep (es : Edges) (i : Nat) (ws : List Weight)
    (order : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < i + ws.length) (matchW : Matches es i ws) :
    Flow (crossing es i) (ws.map Weight.block) ∧
    total outgoing (ws.map Weight.block) = future es i := by
  induction ws generalizing i with
  | nil =>
    have e : crossing es i = 0 ∧ future es i = 0 := by
      simp only [List.length_nil,Nat.add_zero] at order
      induction es with
      | nil => simp [crossing,future]
      | cons a es ih =>
        have := order a (by simp)
        have h := ih (fun b hb => order b (by simp [hb])) (by trivial)
        simp only [crossing,future,List.countP_cons,decide_eq_true_eq] at h ⊢
        grind
    rw [e.1,e.2]
    exact ⟨.stop,rfl⟩
  | cons w ws ih =>
    obtain ⟨u,v,f⟩ := matchW
    obtain ⟨a,b,c⟩ := balance es i (fun x hx => (order x hx).1)
    obtain ⟨j,k⟩ := ih (i+1) (by
      intro x hx
      have d := order x hx
      simp only [List.length_cons] at d
      omega) f
    simp only [List.map_cons]
    constructor
    · apply Flow.next
      · rwa [inSize,v]
      · rw [inSize,outSize,u,v,show crossing es i - enters es i + exits es i =
          crossing es (i+1) by omega]
        exact j
    · simp only [total,List.map_cons,List.sum_cons,outSize,u] at k ⊢
      omega

theorem bottVanishing (es : Edges) (ws : List Weight)
    (order : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < ws.length) (matchW : Matches es 0 ws)
    (pos : 0 < es.length) : total degree (ws.map Weight.block) < es.length := by
  obtain ⟨j,k⟩ := sweep es 0 ws (by simpa using order) matchW
  have z : crossing es 0 = 0 ∧ future es 0 = es.length := by
    clear order matchW pos j k
    induction es with
    | nil => simp [crossing,future]
    | cons e es h =>
      simp [crossing,future] at h ⊢
  rw [z.1] at j
  rw [z.2] at k
  exact k ▸ strict j (by omega)

end Plucker
