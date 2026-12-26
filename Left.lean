module
public import Cuts

/-! Bounds and all equality regimes for 0 ≤ t ≤ 2. -/
@[expose] public section
namespace P8
open SimpleGraph Finset Real Bicyclic
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def extra (t : ℝ) (i j : ℕ) := weight t i j - ((i : ℝ) + j) * t / 2
def firstTwo (i j : ℕ) := leaf i + leaf j + delta 3 i j
def step0 (t : ℝ) := if t = 0 then (1 : ℝ) else 0

theorem first_edges : edges G firstTwo = (leaves G : ℝ) + cross G 3 := by
  unfold firstTwo
  rw [edges_add G (fun i j => leaf i + leaf j) (delta 3), endpoints, cross_edges,
    ← leaves_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : G.degree v = 1 <;> simp [leaf, h]

theorem extra_split (s t : ℝ) (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    edges G (weight t) =
      (2 * n + 5 * s / 2 + total G defect) * t + edges G (extra t) := by
  have id : edges G (weight t) =
      edges G (fun i j => t * ((i : ℝ) / 2 + (j : ℝ) / 2) + extra t i j) := by
    congr 1
    funext i j
    unfold extra
    ring
  rw [id, edges_add G (fun i j => t * ((i : ℝ) / 2 + (j : ℝ) / 2)) (extra t),
    edges_scale, endpoints G (fun i => (i : ℝ) / 2)]
  have hy := defect_identity G s he
  rw [hy]
  ring

theorem extra_nonneg (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) (i j : ℕ) :
    0 ≤ extra t i j := by
  apply sub_nonneg.mpr
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ (4 - t ^ 2) * ((i : ℝ) - j) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith only [h]

theorem extra_comm (t : ℝ) (i j : ℕ) : extra t i j = extra t j i := by
  unfold extra weight
  rw [sub_sq_comm, mul_comm (i : ℝ), add_comm (i : ℝ)]

theorem extra_zero (i j : ℕ) (hij : i ≤ j) : extra 0 i j = (j : ℝ) - i := by
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp [extra, weight, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr this)]

theorem jump_bound (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hn : ¬(i = 1 ∧ j = 1)) :
    firstTwo i j + delta 4 i j ≤ (j : ℝ) - i := by
  have h₀ : (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) +
      (jump 3 i j + jump 3 j i) + (jump 4 i j + jump 4 j i) + i ≤ j := by
    unfold jump
    split_ifs <;> omega
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  rw [le_sub_iff_add_le]
  simpa [firstTwo, leaf, delta, Nat.cast_ite, add_assoc] using h₁

theorem extra_ordered (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hn : ¬(i = 1 ∧ j = 1)) :
    penalty t * firstTwo i j + step0 t * delta 4 i j ≤ extra t i j := by
  have hb := jump_bound i j hi hij hn
  by_cases h : t = 0
  · subst t
    rw [extra_zero i j hij]
    simpa [step0, penalty] using hb
  rw [show step0 t = 0 by simp [step0, h], zero_mul, add_zero]
  by_cases h3 : 3 ≤ i
  · have h0 : firstTwo i j = 0 := by
      unfold firstTwo leaf delta jump
      split_ifs <;> first | omega | norm_num
    rw [h0, mul_zero]
    exact extra_nonneg t ht hu i j
  have hlt : i < j ∨ i = 2 ∧ j = 2 := by omega
  rcases hlt with hl|⟨rfl,rfl⟩
  · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
    have hd : (i : ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
    have he := edge_bound t i j ht hu (by linarith) (by linarith)
    have hd4 : 0 ≤ delta 4 i j := by unfold delta; positivity
    have hmul := mul_le_mul_of_nonneg_left (show firstTwo i j ≤ (j : ℝ) - i by linarith)
      (penalty_nonneg t ht hu)
    unfold extra weight
    rw [sub_sq_comm]
    linarith
  · have h0 : firstTwo 2 2 = 0 := by norm_num [firstTwo, leaf, delta, jump]
    rw [h0, mul_zero]
    exact extra_nonneg t ht hu _ _

theorem extra_bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) (i j : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : ¬(i = 1 ∧ j = 1)) :
    penalty t * firstTwo i j + step0 t * delta 4 i j ≤ extra t i j := by
  rcases le_total i j with h|h
  · exact extra_ordered t ht hu i j hi h hn
  have hd (k : ℕ) : delta k i j = delta k j i := by unfold delta; rw [add_comm]
  rw [extra_comm, hd,
    show firstTwo i j = firstTwo j i by unfold firstTwo; rw [hd, add_comm (leaf i)]]
  exact extra_ordered t ht hu j i hj h (by omega)

theorem total_extra (hc : G.Connected) (hn : 4 ≤ n) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    penalty t * (leaves G + (cross G 3 : ℝ)) + step0 t * cross G 4 ≤ edges G (extra t) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hp : ∀ v, 1 ≤ G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  rw [← first_edges, ← cross_edges, ← edges_scale, ← edges_scale, ← edges_add]
  refine edges_le G ?_
  intro u v h
  exact extra_bound t ht hu _ _ (hp u) (hp v)
    (fun h₁ => no_leaf_pair G hc hn u v h h₁.1 h₁.2)

theorem defect_total (hp : ∀ v, 1 ≤ G.degree v) :
    0 ≤ total G defect ∧
    (total G defect = 0 ↔ ∀ v, G.degree v = 2 ∨ G.degree v = 3) := by
  have hd (d : ℕ) (h : 1 ≤ d) : 0 ≤ defect d ∧ (defect d = 0 ↔ d = 2 ∨ d = 3) := by
    by_cases h₀ : d ≤ 3
    · interval_cases d <;> norm_num [defect]
    · have h₁ : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
      have h₂ : 0 < defect d := by
        exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      exact ⟨h₂.le, iff_of_false h₂.ne' (by omega)⟩
  have hnn := fun v (_ : v ∈ univ) => (hd _ (hp v)).1
  refine ⟨sum_nonneg hnn, ?_⟩
  unfold total
  rw [sum_eq_zero_iff_of_nonneg hnn]
  simp [fun v => (hd _ (hp v)).2]

theorem extra_diag (t : ℝ) (ht : 0 ≤ t) (i : ℕ) : extra t i i = 0 := by
  unfold extra weight
  rw [show ((i : ℝ) - i) ^ 2 + i * i * t ^ 2 = ((i : ℝ) * t) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem edge_exact (t : ℝ) (ht : 0 ≤ t) (i j : ℕ) (hi : i = 2 ∨ i = 3)
    (hj : j = 2 ∨ j = 3) : extra t i j = penalty t * firstTwo i j := by
  have h23 : extra t 2 3 = penalty t := by norm_num [extra, weight, penalty]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [extra_diag t ht, firstTwo, leaf, delta, jump, extra_comm t 3 2, h23]

theorem extra_exact (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    edges G (extra t) = penalty t * cross G 3 := by
  have hl : (leaves G : ℝ) = 0 := by
    rw [← leaves_sum]
    apply sum_eq_zero
    intro v _
    rcases h v with hv|hv <;> simp [hv, leaf]
  have he : edges G (extra t) = penalty t * edges G firstTwo := by
    rw [← edges_scale]
    unfold edges
    congr 1
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => edge_exact t ht _ _ (h u) (h v)
  rwa [first_edges, hl, zero_add] at he

theorem small_exact (hc : G.Connected) (hn : 4 ≤ n)
    (h : ∀ v, G.degree v ≤ 3) :
    edges G (extra 0) = leaves G + (cross G 3 : ℝ) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hp : ∀ v, 1 ≤ G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have aux (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hi' : i ≤ 3) (hj' : j ≤ 3)
      (hne : ¬(i = 1 ∧ j = 1)) : extra 0 i j = firstTwo i j := by
    interval_cases i <;> interval_cases j <;>
      norm_num [extra, weight, firstTwo, leaf, delta, jump] at *
  rw [← first_edges]
  unfold edges
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
  exact aux _ _ (hp u) (hp v) (h u) (h v)
    (fun he => no_leaf_pair G hc hn u v ((G.mem_neighborFinset _ _).mp hv) he.1 he.2)

theorem pen_pos (t : ℝ) (ht : 0 ≤ t) (hu : t < 2) : 0 < penalty t := by
  have he := (branch_order t ht).1.mpr (by nlinarith)
  norm_num [weight] at he
  unfold penalty
  linarith

theorem pen_two : penalty 2 = 0 := by norm_num [penalty]

theorem small_iff (hc : G.Connected) (k : ℕ) (hk : 2 ≤ k) (hn : max 4 (2 * k - 2) ≤ n)
    (hm : G.edgeFinset.card + 1 = n + k) :
    (edges G (extra 0) = need n k ↔
      (∀ v, G.degree v ≤ 3) ∧ leaves G + cross G 3 = need n k) := by
  constructor
  · intro ha
    have h := total_extra G hc (by omega) 0 le_rfl (by norm_num)
    rw [ha] at h
    norm_num [penalty, step0] at h
    have h₀ : leaves G + cross G 3 + cross G 4 ≤ need n k := by exact_mod_cast h
    have hh := cuts_ge G hc k hk hn hm
    refine ⟨?_, by omega⟩
    intro u
    by_contra! hu
    obtain ⟨v,hv⟩ := low_vertex G k (by omega) hm (by omega)
    have := cross_pos G hc 4 hu hv
    omega
  · rintro ⟨h,hc'⟩
    rw [small_exact G hc (by omega) h]
    exact_mod_cast hc'

def leftTarget (n k : ℕ) (t : ℝ) :=
  (2 * n + 5 * ((k : ℝ) - 1)) * t + penalty t * need n k

def leftEquality (k : ℕ) (t : ℝ) : Prop :=
  if t = 0 then (∀ v, G.degree v ≤ 3) ∧ leaves G + cross G 3 = need n k
  else (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧ (t = 2 ∨ cross G 3 = need n k)

theorem left_bound (hc : G.Connected) (k : ℕ) (hk : 2 ≤ k)
    (hn : max 4 (2 * k - 2) ≤ n) (hm : G.edgeFinset.card + 1 = n + k)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    leftTarget n k t ≤ edges G (weight t) ∧
      (edges G (weight t) = leftTarget n k t ↔ leftEquality G k t) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hp : ∀ v, 1 ≤ G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have he : (G.edgeFinset.card : ℝ) + 1 = n + (k : ℝ) := by exact_mod_cast hm
  have hs : 2 * (G.edgeFinset.card : ℝ) = 2 * n + 2 * ((k : ℝ) - 1) := by linarith
  have id : edges G (weight t) - leftTarget n k t =
      total G defect * t + (edges G (extra t) - penalty t * need n k) := by
    rw [extra_split G _ t hs, leftTarget]
    ring
  have hd := defect_total G hp
  have hcut : (need n k : ℝ) ≤ leaves G + (cross G 3 : ℝ) := by
    exact_mod_cast cuts_ge G hc k hk hn hm
  have hb : penalty t * need n k ≤ edges G (extra t) := by
    have h0 : 0 ≤ step0 t := by unfold step0; split <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left hcut (penalty_nonneg t ht hu)
    have h2 := total_extra G hc (by omega) t ht hu
    linarith [mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) (cross G 4))]
  constructor
  · rw [← sub_nonneg, id]
    exact add_nonneg (mul_nonneg hd.1 ht) (sub_nonneg.mpr hb)
  rw [← sub_eq_zero, id, leftEquality]
  split
  · rename_i h
    subst t
    simpa [penalty, sub_eq_zero] using small_iff G hc k hk hn hm
  · rename_i h
    have ht' := ht.lt_of_ne (Ne.symm h)
    constructor
    · intro hz
      have hzero : total G defect = 0 := by
        by_contra hne
        have := mul_pos (hd.1.lt_of_ne (Ne.symm hne)) ht'
        linarith
      have good := hd.2.mp hzero
      refine ⟨good, ?_⟩
      by_cases h₂ : t = 2
      · exact .inl h₂
      right
      rw [hzero, extra_exact G t ht good] at hz
      have h₃ := pen_pos t ht (hu.lt_of_ne h₂)
      have h₄ : (cross G 3 : ℝ) = need n k := mul_left_cancel₀ h₃.ne' (by linarith)
      exact_mod_cast h₄
    · rintro ⟨good,h₂⟩
      rw [hd.2.mpr good, extra_exact G t ht good]
      rcases h₂ with rfl|h₂
      · rw [pen_two]
        ring
      · rw [h₂]
        ring

/-- Theorem 1, inequality and equality criterion with both endpoints. -/
theorem theorem1 (k : ℕ) (hk : 2 ≤ k) (hn : max 4 (2 * k - 2) ≤ n)
    (hc : G.Connected) (hm : G.edgeFinset.card + 1 = n + k)
    (l : ℝ) (hl : -2 ≤ l) (hu : l ≤ 2) :
    let t := √(l + 2)
    leftTarget n k t ≤ edges G (weight t) ∧
      (edges G (weight t) = leftTarget n k t ↔ leftEquality G k t) := by
  exact left_bound G hc k hk hn hm _ (Real.sqrt_nonneg _)
    (by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ l + 2)])

theorem cubic_boundary (k : ℕ) (hk : 2 ≤ k) (hn : n = 2 * k - 2)
    (hm : G.edgeFinset.card + 1 = n + k) (h : ∀ v, G.degree v ≤ 3) :
    ∀ v, G.degree v = 3 := by
  have hsum : ∑ v, G.degree v = ∑ _v : Fin n, 3 := by
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  exact fun v => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp hsum v (mem_univ v)

end
end P8
