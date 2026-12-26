module
public import Bicyclic

/-! The unrestricted minimum for t > 2, starting from a connected simple graph. -/
@[expose] public section
open SimpleGraph Finset Real Bicyclic
namespace P8
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Half the sum over the two orientations of each edge. -/
def edges (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ v, ∑ u ∈ G.neighborFinset v, f (G.degree v) (G.degree u)) / 2

def total (f : ℕ → ℝ) : ℝ := ∑ v, f (G.degree v)

theorem endpoints (g : ℕ → ℝ) :
    edges G (fun i j => g i + g j) = total G (fun d => d * g d) := by
  have swap : (∑ v, ∑ u ∈ G.neighborFinset v, g (G.degree u)) =
      ∑ v, ∑ _u ∈ G.neighborFinset v, g (G.degree v) := by
    simp only [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [G.adj_comm j i]
  unfold edges total
  simp only [sum_add_distrib, swap, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

theorem edges_add (f g : ℕ → ℕ → ℝ) :
    edges G (fun i j => f i j + g i j) = edges G f + edges G g := by
  simp only [edges, sum_add_distrib, add_div]

theorem edges_scale (r : ℝ) (f : ℕ → ℕ → ℝ) :
    edges G (fun i j => r * f i j) = r * edges G f := by
  simp only [edges, ← mul_sum, mul_div_assoc]

theorem edges_le {f g : ℕ → ℕ → ℝ}
    (h : ∀ u v, G.Adj u v → f (G.degree u) (G.degree v) ≤ g (G.degree u) (G.degree v)) :
    edges G f ≤ edges G g := by
  unfold edges
  gcongr with u _ v hv
  exact h u v ((G.mem_neighborFinset _ _).mp hv)

def loss (t : ℝ) (i j : ℕ) : ℝ := ((i : ℝ) + j) / 2 - weight t i j / t
def rho (t : ℝ) : ℝ := 5 / 2 - √(6 + 1 / t ^ 2)
def mixed (i j : ℕ) : ℝ := if i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2 then 1 else 0
def leaf (d : ℕ) : ℝ := if d = 1 then 1 else 0
def high (d : ℕ) : ℝ := if 4 ≤ d then d - (3 : ℝ) else 0
def defect (d : ℕ) : ℝ := ((d : ℝ) - 2) * (d - (3 : ℝ)) / 2
def fee (d : ℕ) : ℝ :=
  if d = 1 then 1 / 2 else if 4 ≤ d then
    max ((d : ℝ) / 2 - √d) (((d : ℝ) + 2) / 2 - √(2 * (d : ℝ))) else 0

theorem fee_bound (d : ℕ) (hd : 1 ≤ d) :
    d * fee d ≤ defect d - leaf d / 2 - high d / 8 := by
  by_cases h : 4 ≤ d
  · have hh : (4 : ℝ) ≤ d := by exact_mod_cast h
    simpa [fee, defect, leaf, high, h, show d ≠ 1 by omega] using (Discount.large_degree d hh).le
  · have : d ≤ 3 := by omega
    interval_cases d <;> norm_num [fee, defect, leaf, high]

theorem fee_nonneg (d : ℕ) : 0 ≤ fee d := by
  unfold fee
  split_ifs with _ h
  · norm_num
  · apply le_max_of_le_left
    have hd : (4 : ℝ) ≤ d := by exact_mod_cast h
    have hq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
    nlinarith
  · exact le_rfl

theorem loss23 (t : ℝ) (ht : 2 < t) : loss t 2 3 = rho t ∧ penalty t = -t * rho t := by
  have h : 0 < t := by linarith
  have e : √(6 + 1 / t ^ 2) = √(1 + 6 * t ^ 2) / t := by
    rw [show 6 + 1 / t ^ 2 = (1 + 6 * t ^ 2) / t ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq h.le]
  unfold loss rho penalty
  rw [e]
  constructor
  · norm_num [weight]
  · field_simp
    ring

theorem loss_comm (t : ℝ) (i j : ℕ) : loss t i j = loss t j i := by
  unfold loss weight
  rw [add_comm (i : ℝ), sub_sq_comm, mul_comm (i : ℝ)]

theorem loss_upper (t : ℝ) (ht : 2 < t) (i j : ℕ) :
    loss t i j ≤ ((i : ℝ) + j) / 2 - √((i : ℝ) * j) := by
  have h : 0 < t := by linarith
  refine sub_le_sub_left ((le_div_iff₀ h).mpr ?_) _
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem loss_diag (t : ℝ) (ht : 2 < t) (i : ℕ) : loss t i i = 0 := by
  have h : 0 < t := by linarith
  unfold loss weight
  rw [show ((i : ℝ) - i) ^ 2 + i * i * t ^ 2 = ((i : ℝ) * t) ^ 2 by ring,
    Real.sqrt_sq (by positivity), mul_div_cancel_right₀ _ h.ne']
  ring

theorem fee_ordered (t : ℝ) (ht : 2 < t) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    loss t i j ≤ fee i + fee j + rho t * mixed i j := by
  have hr : 0 < rho t := (Discount.rho_bounds t ht).1
  have h := loss_upper t ht i j
  by_cases hj : 4 ≤ j
  · have hfee : fee j = max ((j : ℝ) / 2 - √j) (((j : ℝ) + 2) / 2 - √(2 * (j : ℝ))) := by
      simp [fee, hj, show j ≠ 1 by omega]
    rw [hfee, show mixed i j = 0 by unfold mixed; split <;> first | omega | rfl, mul_zero, add_zero]
    by_cases he : i = 1
    · subst i
      norm_num at h
      rw [show fee 1 = 1 / 2 by norm_num [fee]]
      linarith [le_max_left ((j : ℝ) / 2 - √j) (((j : ℝ) + 2) / 2 - √(2 * (j : ℝ)))]
    have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have h1 := Real.sqrt_le_sqrt hi'
    have h2 := Real.sqrt_le_sqrt (show (i : ℝ) ≤ j by exact_mod_cast hij)
    have h3 : (√(j : ℝ) - √i) ^ 2 ≤ (√(j : ℝ) - √2) ^ 2 := by
      gcongr
    have h4 := le_max_right ((j : ℝ) / 2 - √j) (((j : ℝ) + 2) / 2 - √(2 * (j : ℝ)))
    rw [Real.sqrt_mul (by positivity)] at h
    rw [Real.sqrt_mul (by positivity)] at h4 ⊢
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) i), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      fee_nonneg i]
  · have h3 : j ≤ 3 := by omega
    by_cases he : i = 1
    · subst i
      have h4 : (j : ℝ) ≤ 3 := by exact_mod_cast h3
      have h5 : (j : ℝ) / 2 ≤ √j :=
        Real.le_sqrt_of_sq_le (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      norm_num at h
      rw [show fee 1 = 1 / 2 by norm_num [fee], show mixed 1 j = 0 by simp [mixed]]
      linarith [fee_nonneg j]
    by_cases heq : i = j
    · subst j
      rw [loss_diag t ht, show mixed i i = 0 by unfold mixed; split <;> first | omega | rfl]
      nlinarith [fee_nonneg i]
    have he2 : i = 2 := by omega
    have he3 : j = 3 := by omega
    subst i j
    norm_num [(loss23 t ht).1, mixed, fee]

theorem edge_fee (t : ℝ) (ht : 2 < t) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    loss t i j ≤ fee i + fee j + rho t * mixed i j := by
  rcases le_total i j with h|h
  · exact fee_ordered t ht i j hi h
  rw [loss_comm, add_comm (fee i), show mixed i j = mixed j i by
      unfold mixed; split_ifs <;> first | rfl | omega]
  exact fee_ordered t ht j i hj h

theorem handshake (s : ℝ) (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    (∑ v, (G.degree v : ℝ)) = 2 * n + s := by
  rw [← he]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem defect_identity (s : ℝ) (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    total G defect = total G (fun d => (d : ℝ) * (d / 2 : ℝ)) -
      5 / 2 * (2 * n + s) + 3 * n := by
    rw [← handshake G s he, show 3 * (n : ℝ) = ∑ _v : Fin n, (3 : ℝ) by simp [mul_comm]]
    unfold total
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold defect
    ring

theorem index_split (s t : ℝ) (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    edges G (weight t) / t =
      2 * n + 5 * s / 2 + total G defect - edges G (loss t) := by
  have aux : edges G (fun i j => (i : ℝ) / 2 + (j : ℝ) / 2) =
      edges G (loss t) + t⁻¹ * edges G (weight t) := by
    rw [← edges_scale, ← edges_add]
    congr 1
    funext i j
    unfold loss
    ring
  rw [endpoints G (fun i => (i : ℝ) / 2)] at aux
  have hy := defect_identity G s he
  rw [hy, aux]
  ring

def hit (k d : ℕ) : ℝ := if d = k then 1 else 0

theorem mixed_cap (k : ℕ) (hk : k = 2 ∨ k = 3) :
    edges G mixed ≤ total G (fun d => d * hit k d) := by
  rw [← endpoints]
  apply edges_le
  intro u v _
  unfold mixed hit
  split_ifs <;> first | norm_num1; done | omega

theorem incidence (hp : ∀ v, 1 ≤ G.degree v) (s : ℝ)
    (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    edges G mixed ≤ min (3 * s) (2 * (n - s)) + 3 * total G leaf + 2 * total G high := by
  have h₁ (d : ℕ) : 0 ≤ leaf d := by unfold leaf; split <;> norm_num
  have h₂ (d : ℕ) : 0 ≤ high d := by
    unfold high
    split_ifs with h
    · have : (4 : ℝ) ≤ d := by exact_mod_cast h
      linarith
    · exact le_rfl
  apply Discount.incidence_cap
  · exact sum_nonneg fun i _ => h₁ _
  · exact sum_nonneg fun i _ => h₂ _
  · refine (mixed_cap G 3 (.inr rfl)).trans ?_
    have id : 3 * (s + total G leaf) = ∑ v, 3 * ((G.degree v : ℝ) - 2 + leaf (G.degree v)) := by
      simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, handshake G s he, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, total]
      ring
    rw [id]
    apply sum_le_sum
    intro v _
    have hh := hp v
    simp only [hit, leaf]
    split_ifs <;> try omega
    · simp_all only [Nat.cast_ofNat]; norm_num
    · simp_all only [Nat.cast_one]; norm_num
    · have : (2 : ℝ) ≤ G.degree v := by exact_mod_cast (show 2 ≤ G.degree v by omega)
      linarith
  · refine (mixed_cap G 2 (.inl rfl)).trans ?_
    have id : 2 * (n - s + total G high) = ∑ v, 2 * (3 - (G.degree v : ℝ) + high (G.degree v)) := by
      simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, handshake G s he, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, total]
      ring
    rw [id]
    apply sum_le_sum
    intro v _
    simp only [hit, high]
    split_ifs <;> try omega
    · simp_all only [Nat.cast_ofNat]; norm_num
    · linarith
    · have : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast (show G.degree v ≤ 3 by omega)
      linarith

theorem loss_bound (hp : ∀ v, 1 ≤ G.degree v) (t : ℝ) (ht : 2 < t) :
    edges G (loss t) ≤ total G leaf / 2 + edges G mixed * rho t +
      (total G defect - total G leaf) - total G high / 8 := by
  have hb : edges G (loss t) ≤
      edges G (fun i j => fee i + fee j + rho t * mixed i j) :=
    edges_le G (fun u v _ => edge_fee t ht _ _ (hp u) (hp v))
  rw [edges_add G (fun i j => fee i + fee j) (fun i j => rho t * mixed i j),
    endpoints, edges_scale] at hb
  have hf : total G (fun d => d * fee d) ≤
      total G (fun d => defect d - leaf d / 2 - high d / 8) :=
    sum_le_sum fun i _ => fee_bound _ (hp i)
  simp only [total, sum_sub_distrib, ← sum_div] at hf hb ⊢
  linarith

theorem good_loss (t : ℝ) (ht : 2 < t) (h : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    edges G (loss t) = rho t * edges G mixed := by
  rw [← edges_scale]
  unfold edges
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rcases h u with hu|hu <;> rcases h v with hv|hv <;>
    simp [hu, hv, mixed, loss_diag t ht, (loss23 t ht).1, loss_comm t 3 2]

theorem strict_loss (hp : ∀ v, 1 ≤ G.degree v) (s t : ℝ) (ht : 2 < t)
    (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s)
    (h : ¬∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    edges G (loss t) < total G defect + min (3 * s) (2 * (n - s)) * rho t := by
  have hn (d : ℕ) : 0 ≤ leaf d := by unfold leaf; split <;> norm_num
  have hl (d : ℕ) : 0 ≤ high d := by
    unfold high
    split_ifs with h
    · have : (4 : ℝ) ≤ d := by exact_mod_cast h
      linarith
    · exact le_rfl
  refine Discount.strict_margin _ (total G leaf) (total G high) _ _ _ _
    (Discount.rho_bounds t ht).1 (Discount.rho_bounds t ht).2
    (sum_nonneg fun _ _ => hn _) ?_ (incidence G hp s he) (loss_bound G hp t ht)
  push Not at h
  obtain ⟨v,h₂,h₃⟩ := h
  unfold total
  rw [← sum_add_distrib]
  refine sum_pos' (fun i _ => add_nonneg (hn _) (hl _)) ⟨v,mem_univ _,?_⟩
  have h₁ := hp v
  by_cases hv : G.degree v = 1
  · simp [leaf, high, hv]
  · have h₄ : 4 ≤ G.degree v := by omega
    have hh : (4 : ℝ) ≤ G.degree v := by exact_mod_cast h₄
    simp [leaf, high, hv, h₄]
    linarith

def cap (n : ℕ) (s : ℝ) : ℝ := min (3 * s) (2 * (n - s))

def target (n : ℕ) (s t : ℝ) : ℝ := (2 * n + 5 * s / 2) * t + cap n s * penalty t

/-- The sharp inequality and its equality criterion. No degree bound or cut
    hypothesis. Attainment is a separate construction in the paper. -/
theorem right_bound (hc : G.Connected) (hn : 2 ≤ n) (s t : ℝ) (ht : 2 < t)
    (he : 2 * (G.edgeFinset.card : ℝ) = 2 * n + s) :
    target n s t ≤ edges G (weight t) ∧
    (edges G (weight t) = target n s t ↔
      (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧ edges G mixed = cap n s) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hp : ∀ v, 1 ≤ G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have hpos : 0 < t := by linarith
  have hr : 0 < rho t := (Discount.rho_bounds t ht).1
  have id : edges G (weight t) - target n s t =
      (total G defect + cap n s * rho t - edges G (loss t)) * t := by
    have h := (div_eq_iff hpos.ne').mp (index_split G s t he)
    rw [h, target, (loss23 t ht).2]
    ring
  by_cases good : ∀ v, G.degree v = 2 ∨ G.degree v = 3
  · have zero (f : ℕ → ℝ) (h₂ : f 2 = 0) (h₃ : f 3 = 0) : total G f = 0 := by
      apply sum_eq_zero
      intro v _
      rcases good v with h|h <;> simp [h,h₂,h₃]
    have hcap : edges G mixed ≤ cap n s := by
      have h := incidence G hp s he
      rw [zero leaf (by simp [leaf]) (by simp [leaf]),
          zero high (by simp [high]) (by simp [high])] at h
      simpa [cap] using h
    rw [zero defect (by norm_num [defect]) (by norm_num [defect]), good_loss G t ht good] at id
    have fac : edges G (weight t) - target n s t =
        (cap n s - edges G mixed) * rho t * t := by rw [id]; ring
    constructor
    · exact sub_nonneg.mp (fac.symm ▸ mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hcap) hr.le) hpos.le)
    · rw [← sub_eq_zero, fac, mul_eq_zero_iff_right hpos.ne', mul_eq_zero_iff_right hr.ne',
        sub_eq_zero, eq_comm]
      exact (and_iff_right good).symm
  · have h := strict_loss G hp s t ht he good
    have lt : target n s t < edges G (weight t) := by
      rw [← sub_pos, id]
      exact mul_pos (sub_pos.mpr h) hpos
    exact ⟨lt.le, iff_of_false lt.ne' (fun h => good h.1)⟩

/-- Theorem 4 with the paper's order, edge count and parameter. -/
theorem theorem4 (k : ℕ) (_hk : 2 ≤ k) (hn : max 4 (2 * k - 2) ≤ n)
    (hc : G.Connected) (hm : G.edgeFinset.card + 1 = n + k)
    (l : ℝ) (hl : 2 < l) :
    let t := √(l + 2)
    let s := 2 * ((k : ℝ) - 1)
    target n s t ≤ edges G (weight t) ∧
    (edges G (weight t) = target n s t ↔
      (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧ edges G mixed = cap n s) := by
  have he : (G.edgeFinset.card : ℝ) + 1 = n + (k : ℝ) := by exact_mod_cast hm
  have hs : 2 * (G.edgeFinset.card : ℝ) = 2 * n + 2 * ((k : ℝ) - 1) := by linarith
  have ht : 2 < √(l + 2) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ l + 2), Real.sqrt_nonneg (l + 2)]
  exact right_bound G hc (by omega) _ _ ht hs

end
end P8
