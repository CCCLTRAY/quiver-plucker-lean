import Init

/-! Bott inversions for two blocks. Store the second block with its sign
reversed, so that swapping the two roles leaves the comparison symmetric. -/
namespace Plucker
set_option autoImplicit false

private theorem fit (u v : List Int) (h : u.Nodup) (i : ∀ x ∈ u, x ∈ v) :
    u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have m := i x (by simp)
    have d := ih (v.erase x) b (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (i y (by simp [hy])))
    rw [List.length_erase_of_mem m] at d
    cases v <;> simp_all

private theorem slots (l : List Int) (lo hi : Int) (h : l.Nodup)
    (i : ∀ z ∈ l, lo ≤ z ∧ z < hi) : l.length ≤ (hi-lo).toNat := by
  let v := (List.range (hi-lo).toNat).map (fun k : Nat => lo + k)
  have e := fit l v h (by
    intro x hx
    have := i x hx
    exact List.mem_map.mpr ⟨(x-lo).toNat,List.mem_range.mpr (by omega),by omega⟩)
  simpa [v] using e

def hits (x : Int) (b : List Int) := (b.filter (fun y => decide (0 < x+y))).length

def inv (a b : List Int) := (a.map (fun x => hits x b)).sum

-- Decode a shifted partition from its decreasing list of occupied slots.
def boxes (lo : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (x - lo - xs.length).toNat + boxes lo xs

def Regular (a b : List Int) : Prop := ∀ x ∈ a, ∀ y ∈ b, x+y ≠ 0

theorem rowBound (a b : List Int) (lo : Int)
    (ha : a.Pairwise (· > ·)) (hb : b.Pairwise (· > ·))
    (low : ∀ x ∈ a, lo ≤ x) (high : ∀ y ∈ b, y ≤ -lo)
    (reg : Regular a b) : inv a b ≤ boxes lo a := by
  induction a with
  | nil => simp [inv,boxes]
  | cons x xs ih =>
    obtain ⟨top,ord⟩ := List.pairwise_cons.mp ha
    have small := ih ord (fun z hz => low z (by simp [hz]))
      (fun z hz => reg z (by simp [hz]))
    let c := b.filter (fun y => decide (0 < x+y))
    have sub (y : Int) (hy : y ∈ c) : y ∈ b ∧ 0 < x+y := by
      simpa [c] using hy
    have clean : (xs ++ c.map (fun y => -y)).Nodup := by
      rw [List.nodup_append]
      refine ⟨ord.imp (by intros; omega), ?_, ?_⟩
      · change (c.map (fun y => -y)).Pairwise (· ≠ ·)
        rw [List.pairwise_map]
        have hd : c.Pairwise (· > ·) := hb.sublist List.filter_sublist
        exact hd.imp (by intros; omega)
      · intro u hu v hv
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
        have := reg u (by simp [hu]) y (sub y hy).1
        omega
    have bound := slots _ lo x clean (by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ⟨low z (by simp [hz]), top z hz⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        have := high y (sub y hy).1
        have := (sub y hy).2
        omega)
    rw [List.length_append,List.length_map] at bound
    change _ + hits x b ≤ _ at bound
    rw [show inv (x :: xs) b = hits x b + inv xs b by simp [inv], boxes]
    omega

theorem flip (a b : List Int) : inv a b = inv b a := by
  have step (x : Int) (u v : List Int) : inv v (x :: u) = hits x v + inv v u := by
    induction v with
    | nil => simp [inv,hits]
    | cons y ys ih =>
      rw [show inv (y :: ys) (x :: u) = hits y (x :: u) + inv ys (x :: u) by simp [inv],
          show inv (y :: ys) u = hits y u + inv ys u by simp [inv], ih]
      by_cases h : 0 < x + y
      · have k : 0 < y + x := by omega
        simp [hits,h,k]; omega
      · have k : ¬0 < y + x := by omega
        simp [hits,h,k]; omega
  induction a with
  | nil =>
    clear step
    induction b with
    | nil => rfl
    | cons y ys ih =>
      rw [show inv (y :: ys) [] = hits y [] + inv ys [] by simp [inv], ← ih]
      simp [hits,inv]
  | cons x xs ih =>
    rw [step, ← ih]
    simp [inv]

structure Block where
  a : List Int
  b : List Int
  m : Nat
  decA : a.Pairwise (· > ·)
  decB : b.Pairwise (· > ·)
  floorA : ∀ x ∈ a, 1 - (a.length : Int) - m ≤ x
  ceilA : ∀ x ∈ a, x ≤ (b.length : Int)
  floorB : ∀ y ∈ b, -(b.length : Int) ≤ y
  ceilB : ∀ y ∈ b, y ≤ (a.length : Int) - 1
  nonsingular : Regular a b

def outgoing (v : Block) := boxes (1 - (v.a.length : Int) - v.m) v.a
def incoming (v : Block) := boxes (-(v.b.length : Int)) v.b
def degree (v : Block) := inv v.a v.b

theorem localBound (v : Block) : degree v ≤ outgoing v ∧ degree v ≤ incoming v := by
  unfold degree outgoing incoming
  constructor
  · apply rowBound _ _ _ v.decA v.decB v.floorA _ v.nonsingular
    intro y hy
    have := v.ceilB y hy
    omega
  · rw [flip]
    apply rowBound _ _ _ v.decB v.decA v.floorB
    · intro x hx
      have := v.ceilA x hx
      omega
    · intro y hy x hx
      have := v.nonsingular x hx y hy
      omega

-- Sweep a topological ordering. The counter is the total degree on
-- arrows crossing the cut. At the end all units must be consumed.
inductive Flow : Nat → List Block → Prop
  | stop : Flow 0 []
  | next {k : Nat} {v : Block} {vs : List Block}
      (pay : incoming v ≤ k)
      (rest : Flow (k - incoming v + outgoing v) vs) : Flow k (v :: vs)

def total (f : Block → Nat) (vs : List Block) := (vs.map f).sum

theorem weak (vs : List Block) : total degree vs ≤ total outgoing vs := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have := (localBound v).1
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem strict {vs : List Block} (h : Flow 0 vs) (hp : 0 < total outgoing vs) :
    total degree vs < total outgoing vs := by
  induction vs with
  | nil => simp [total] at hp
  | cons v vs ih =>
    cases h with
    | next pay rest =>
      have := (localBound v).2
      have := weak vs
      by_cases p : outgoing v = 0
      · simp only [p,Nat.zero_sub,Nat.add_zero] at rest
        simp [total,p] at hp
        have := ih rest hp
        simp only [total,List.map_cons,List.sum_cons] at *
        omega
      · simp only [total,List.map_cons,List.sum_cons] at *
        omega

-- In total degree -1, no cut can carry more than one unit.
theorem cutBound {k : Nat} {vs : List Block} (h : Flow k vs)
    (limit : k + total outgoing vs ≤ total degree vs + 1) :
    ∀ v ∈ vs, incoming v ≤ 1 ∧ outgoing v ≤ 1 := by
  induction h with
  | stop => simp
  | @next k v vs pay rest ih =>
    have a := weak vs
    have b := localBound v
    simp only [total,List.map_cons,List.sum_cons] at limit a ih
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · exact ih (by omega) w hw
end Plucker
