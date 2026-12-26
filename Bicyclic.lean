module
public import Discount
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic

@[expose] public section
open SimpleGraph Finset Real
namespace Bicyclic
noncomputable section

/-- Reparametrisation t = sqrt (lambda+2). -/
def gap (t : ℝ) : ℝ := √(1+2*t^2) + t - √(1+12*t^2)

theorem gap_factor (t : ℝ) :
    gap t * ((√(1+2*t^2)+t+√(1+12*t^2))*(2*√(1+2*t^2)+9*t)) =
      t*(4-73*t^2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1+2*t^2 by positivity)
  have k := Real.sq_sqrt (show (0:ℝ) ≤ 1+12*t^2 by positivity)
  unfold gap
  linear_combination (2*√(1+2*t^2)+13*t)*h - (2*√(1+2*t^2)+9*t)*k

theorem reversal (l : ℝ) (hl : -2 < l) :
    (0 < gap (√(l+2)) ↔ l < -142/73) ∧
    (gap (√(l+2)) = 0 ↔ l = -142/73) ∧
    (gap (√(l+2)) < 0 ↔ -142/73 < l) := by
  let t := √(l+2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t^2 = l+2 := Real.sq_sqrt (by linarith)
  let v := (√(1+2*t^2)+t+√(1+12*t^2))*(2*√(1+2*t^2)+9*t)
  have hv : 0 < v := by dsimp [v]; positivity
  have h : gap t*v = t*(4-73*(l+2)) := by rw [← ht2]; exact gap_factor t
  have a : 0 < gap t ↔ 0 < 4-73*(l+2) := by
    rw [← mul_pos_iff_of_pos_right hv,h,mul_pos_iff_of_pos_left ht]
  have b : gap t < 0 ↔ 4-73*(l+2) < 0 := by
    rw [← mul_lt_mul_iff_left₀ hv, zero_mul, h, ← mul_zero t, mul_lt_mul_iff_right₀ ht, mul_zero]
  have c : gap t = 0 ↔ 4-73*(l+2) = 0 := by
    rw [← mul_eq_zero_iff_right hv.ne',h,mul_eq_zero_iff_left ht.ne']
  change (0 < gap t ↔ _) ∧ (gap t = 0 ↔ _) ∧ (gap t < 0 ↔ _)
  rw [a,b,c]
  constructor
  · constructor <;> intro <;> linarith
  constructor <;> constructor <;> intro <;> linarith

theorem nonnegative_regime (l : ℝ) (h : 0 ≤ l) : gap (√(l+2)) < 0 :=
  (reversal l (by linarith)).2.2.mpr (by linarith)

/-- Two triangles sharing vertex 0. true gives two tails, false one. -/
def link (b : Bool) (i j : ℕ) : Prop :=
  (i = 0 ∧ 1 ≤ j ∧ j ≤ 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
  (i = (if b then 2 else 1) ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨
  (i = (if b then 1 else 6) ∧ j = 7) ∨ (7 ≤ i ∧ j = i+1)

abbrev V (m : ℕ) := Fin (m+9)
def G (b : Bool) (m : ℕ) : SimpleGraph (V m) where
  Adj u v := link b u.val v.val ∨ link b v.val u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by unfold link at h; split_ifs at h <;> omega⟩

instance decAdj (b : Bool) (m : ℕ) : DecidableRel (G b m).Adj :=
  fun _ _ => Classical.propDecidable _

theorem connected (b : Bool) (m : ℕ) : (G b m).Connected := by
  have h : ∀ i : V m, (G b m).Reachable 0 i := by
    intro i
    induction i using WellFounded.induction (measure (fun i : V m => i.val)).wf with
    | h i ih =>
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        subst i; exact .refl _
      have ex : ∃ j : V m, j.val < i.val ∧ (G b m).Adj j i := by
        let k := if i.val ≤ 4 then 0 else if i.val = 5 then (if b then 2 else 1)
                 else if i.val = 7 then (if b then 1 else 6) else i.val-1
        have hki : k < i.val := by unfold k; split_ifs <;> omega
        refine ⟨⟨k,by omega⟩,hki,Or.inl ?_⟩
        change link b k i.val
        unfold link k; split_ifs <;> omega
      obtain ⟨j,hj,hji⟩ := ex
      exact (ih j hj).trans hji.reachable
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

theorem triangles (b : Bool) (m : ℕ) :
    (G b m).Adj 0 1 ∧ (G b m).Adj 1 2 ∧ (G b m).Adj 2 0 ∧
    (G b m).Adj 0 3 ∧ (G b m).Adj 3 4 ∧ (G b m).Adj 4 0 := by
  simp [G,link, Nat.mod_eq_of_lt (show 1 < m+9 by omega),
    Nat.mod_eq_of_lt (show 2 < m+9 by omega), Nat.mod_eq_of_lt (show 3 < m+9 by omega),
    Nat.mod_eq_of_lt (show 4 < m+9 by omega)]


def deg (b : Bool) (m i : ℕ) : ℕ :=
  if i = 0 then 4 else if i = 1 ∨ (b ∧ i = 2) then 3 else
  if i = m+8 ∨ (b ∧ i = 6) then 1 else 2

set_option maxHeartbeats 1600000 in
-- The neighbor descriptions below cover all fixed vertices and the variable path.
theorem degrees (b : Bool) (m : ℕ) (i : V m) :
    (G b m).degree i = deg b m i.val := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hs : i.val < 8
  · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    cases b <;> rcases hcases with h | h | h | h | h | h | h | h
    · have he : (G false m).neighborFinset i =
          {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg]
    · have he : (G false m).neighborFinset i = {⟨0, by omega⟩, ⟨4, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨0, by omega⟩, ⟨3, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨1, by omega⟩, ⟨6, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨5, by omega⟩, ⟨7, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G false m).neighborFinset i = {⟨6, by omega⟩, ⟨8, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, Bool.false_eq_true, ↓reduceIte, h,
          mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i =
          {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i = {⟨0, by omega⟩, ⟨4, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i = {⟨0, by omega⟩, ⟨3, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg]
    · have he : (G true m).neighborFinset i = {⟨2, by omega⟩, ⟨6, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
    · have he : (G true m).neighborFinset i = {⟨5, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_singleton, Fin.ext_iff]
        norm_num
      rw [he, h]
      simp [deg]
    · have he : (G true m).neighborFinset i = {⟨1, by omega⟩, ⟨8, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, ↓reduceIte, h, mem_insert, mem_singleton, Fin.ext_iff]
        norm_num; omega
      rw [he, h]
      simp [deg, Fin.ext_iff]
  · by_cases hl : i.val = m+8
    · have he : (G b m).neighborFinset i = {⟨i.val-1,by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, mem_singleton, Fin.ext_iff]
        split_ifs <;> omega
      rw [he,card_singleton]
      unfold deg; split_ifs <;> omega
    · have he : (G b m).neighborFinset i = {⟨i.val-1,by omega⟩,⟨i.val+1,by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp only [G, link, mem_insert, mem_singleton, Fin.ext_iff]
        split_ifs <;> omega
      rw [he,card_pair (by rw [Ne, Fin.ext_iff]; dsimp; omega)]
      unfold deg; split_ifs <;> omega

theorem chemical (b : Bool) (m : ℕ) : ∀ i, (G b m).degree i ≤ 4 := by
  intro i
  rw [degrees]; unfold deg; split_ifs <;> omega

theorem edge_count (b : Bool) (m : ℕ) : (G b m).edgeFinset.card = m+10 := by
  have h := (G b m).sum_degrees_eq_twice_card_edges
  simp_rw [degrees] at h
  have hsum : (∑ i : V m, deg b m i.val) = 2*(m+10) := by
    change (∑ i : Fin (m+8+1), deg b m i.val) = _
    rw [Fin.sum_univ_castSucc]
    let f : ℕ → ℕ := deg b m
    have part : (∑ i : Fin (m+8), f i.val) =
        (∑ i : Fin 8, f i.val) + ∑ i : Fin m, f (8+i.val) := by
      have aux : ∀ k : ℕ, k = 8+m → (∑ i : Fin k, f i.val) =
          (∑ i : Fin 8, f i.val) + ∑ i : Fin m, f (8+i.val) := by
        intro k eq; subst k; exact Fin.sum_univ_add _
      exact aux _ (by omega)
    have tail : ∀ i : Fin m, f (8+i.val) = 2 := by
      intro i; unfold f deg; split_ifs <;> omega
    change (∑ i : Fin (m+8), f i.val) + f (m+8) = _
    rw [part]
    have last : f (m+8) = 1 := by simp [f,deg]
    simp_rw [last, tail]
    cases b <;> norm_num [Fin.sum_univ_succ, f, deg] <;> omega
  omega

open scoped Classical in
/-- Sum over the orientation from smaller to larger vertex number. -/
def entry (b : Bool) (m : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if link b i j then w (deg b m i) (deg b m j) else 0

def cost (b : Bool) (m : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i : V m, ∑ j : V m, entry b m w i.val j.val

theorem oriented (b : Bool) (m : ℕ) (i j : V m) :
    link b i.val j.val ↔ (G b m).Adj i j ∧ i.val < j.val := by
  change link b i.val j.val ↔ (link b i.val j.val ∨ link b j.val i.val) ∧ _
  have lt (x y : ℕ) (h : link b x y) : x < y := by unfold link at h; split_ifs at h <;> omega
  constructor
  · exact fun h => ⟨Or.inl h,lt _ _ h⟩
  · rintro ⟨h|h,hlt⟩
    · exact h
    · exact False.elim (Nat.lt_asymm hlt (lt _ _ h))

private theorem truncate (m : ℕ) (f : ℕ → ℝ) (h : ∀ i, 8 ≤ i → f i = 0) :
    (∑ i : V m, f i.val) = ∑ i : Fin 8, f i.val := by
  have aux : ∀ k : ℕ, k = 8+(m+1) → (∑ i : Fin k, f i.val) =
      (∑ i : Fin 8, f i.val) + ∑ i : Fin (m+1), f (8+i.val) := by
    intro k eq; subst k; exact Fin.sum_univ_add _
  rw [aux (m+9) (by omega)]
  simp [h]

private theorem cancel (m : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) (h : 8 ≤ i ∨ 8 ≤ j) :
    entry false m w i j - entry true m w i j = 0 := by
  by_cases ha : 7 ≤ i ∧ j = i+1
  · have h1 : link false i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha)))))
    have h2 : link true i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha)))))
    have eq (k : ℕ) (hk : 7 ≤ k) : deg false m k = deg true m k := by
      cases ha
      simp [deg, show k ≠ 2 by omega, show k ≠ 6 by omega]
    simp [entry, h1, h2, eq i ha.1, eq j (by omega)]
  · have no (b : Bool) : ¬link b i j := by unfold link; split_ifs <;> omega
    simp [entry, no]

set_option maxHeartbeats 2400000 in
-- Only the leading eight by eight block survives cancellation.
theorem cost_difference (m : ℕ) (w : ℕ → ℕ → ℝ) :
    cost false m w - cost true m w =
    w 4 2 - w 4 3 - w 3 3 + 2*w 2 2 - w 2 1 := by
  unfold cost
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  let e := fun i j => entry false m w i j - entry true m w i j
  have h (i : ℕ) : (∑ j : V m, e i j.val) = ∑ j : Fin 8, e i j.val :=
    truncate m (e i) (fun j hj => cancel m w i j (.inr hj))
  change (∑ i : V m, ∑ j : V m, e i.val j.val) = _
  simp_rw [h]
  rw [truncate m (fun i => ∑ j : Fin 8, e i j.val) (fun i hi =>
    sum_eq_zero fun j _ => cancel m w i _ (.inl hi))]
  norm_num [Fin.sum_univ_succ, e, entry, link, deg]
  ring

/-- Edge weight at t = sqrt (lambda+2). -/
def weight (t : ℝ) (i j : ℕ) : ℝ :=
  √(((i:ℝ)-j)^2 + i*j*t^2)

theorem family_gap (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cost false m (weight t) - cost true m (weight t) = gap t := by
  rw [cost_difference]
  have h1 : weight t 4 2 = 2*√(1+2*t^2) := by
    unfold weight
    push_cast
    rw [show ((4:ℝ)-2)^2 + 4*2*t^2 = 2^2*(1+2*t^2) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  have eq (i : ℕ) : weight t i i = i*t := by
    unfold weight
    rw [show ((i:ℝ)-i)^2 + i*i*t^2 = ((i:ℝ)*t)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [h1,eq,eq]
  norm_num [weight,gap]
  ring

/-- The two possible branch placements of a leafless chemical bicyclic graph.
    Left side is the cost with the two trivalent vertices nonadjacent
    minus the cost with them adjacent. -/
theorem branch_order (t : ℝ) (ht : 0 ≤ t) :
    (0 < 2 * weight t 2 3 - 5*t ↔ t^2 < 4) ∧
    (2 * weight t 2 3 - 5*t < 0 ↔ 4 < t^2) := by
  have hp : 0 < 2 * weight t 2 3 + 5*t := by
    norm_num [weight]
    positivity
  have hw : weight t 2 3 ^ 2 = 1 + 6*t^2 := by
    unfold weight
    norm_num
    rw [Real.sq_sqrt (by positivity)]
  have hf : (2 * weight t 2 3 - 5*t) * (2 * weight t 2 3 + 5*t) = 4-t^2 := by
    linear_combination 4*hw
  constructor
  · rw [← mul_pos_iff_of_pos_right hp, hf]; exact sub_pos
  · rw [← mul_lt_mul_iff_left₀ hp, zero_mul, hf]; exact sub_neg

/-- The extra contribution of an edge of type (2,3). -/
def penalty (t : ℝ) := √(1+6*t^2) - 5*t/2

theorem penalty_nonneg (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) : 0 ≤ penalty t := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 1+6*t^2 by positivity)
  have hp := Real.sqrt_nonneg (1+6*t^2)
  unfold penalty
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2+t by positivity)]

/-- A single inequality handles arbitrarily large upper degrees.
The real variables a,b are the ordered endpoint degrees. -/
theorem edge_bound (t a b : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2)
    (hab : a ≤ b) (h : a + b ≤ 5 * (b - a)) :
    (a+b)*t/2 + (b-a)*penalty t ≤ √((b-a)^2 + a*b*t^2) := by
  have hp := penalty_nonneg t ht hu
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 1+6*t^2 by positivity)
  have id : (b-a)^2 + a*b*t^2 - ((a+b)*t/2+(b-a)*penalty t)^2 =
      (5*(b-a)-(a+b))*(b-a)*t*penalty t := by
    unfold penalty
    linear_combination -(b-a)^2*sq
  have hx : 0 ≤ (5*(b-a)-(a+b))*(b-a)*t*penalty t :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab)) ht) hp
  exact Real.le_sqrt_of_sq_le (by linarith only [hx,id])

/-- The cut calculation uses the high degree sum, parity and simplicity.
Here e counts internal edges of the high set, c is the size of the cut,
h counts its vertices and a counts leaves. -/
theorem cut_bound (k a c h e : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hh : 1 ≤ h) (hex : h ≤ 2 * (k - 1) + a)
    (hsum : c + 2 * e = 2 * h + 2 * (k - 1) + a) (hs : 2 * e ≤ h * (h - 1)) :
    (if k = 2 then 4 else 2) ≤ a+c := by
  split
  · subst k
    by_cases ha : a ≤ 1
    · have hb : h ≤ 3 := by omega
      interval_cases h <;> norm_num at hs <;> omega
    · omega
  · omega

/-- Summation after the cut and degree identities. -/
theorem lower_from_counts (t base defect cuts need extra : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 2) (hd : 0 ≤ defect)
    (hc : need ≤ cuts) (he : cuts * penalty t ≤ extra) :
    base*t + need*penalty t ≤ (base+defect)*t + extra := by
  have hp := penalty_nonneg t ht hu
  nlinarith [mul_nonneg hd ht, mul_le_mul_of_nonneg_right hc hp]


/-- Difference of the two saturated-core candidates on F(3,q) of order 3q+3. -/
def topGap (x : ℝ) := √(4 + 3*x) + 2*√(1 + 12*x) + 4*√x - 8*√(1 + 2*x)

theorem top_left : topGap (9996/10000 : ℝ) < 0 := by
  unfold topGap
  have h0 : √(4 + 3*(9996/10000 : ℝ)) ≤ 26455245227/10^10 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h1 : √(1 + 12*(9996/10000 : ℝ)) ≤ 36048855738/10^10 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h2 : √(9996/10000 : ℝ) ≤ 9997999800/10^10 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h3 : 17318198520/10^10 ≤ √(1 + 2*(9996/10000 : ℝ)) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  linarith

theorem top_right : 0 < topGap (9997/10000 : ℝ) := by
  unfold topGap
  have h0 : 26455812215/10^10 ≤ √(4 + 3*(9997/10000 : ℝ)) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h1 : 36050520107/10^10 ≤ √(1 + 12*(9997/10000 : ℝ)) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : 9998499887/10^10 ≤ √(9997/10000 : ℝ) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h3 : √(1 + 2*(9997/10000 : ℝ)) ≤ 17318775939/10^10 := by
    rw [Real.sqrt_le_iff]; norm_num
  linarith

/-- The numerical margin requested for bicyclic graphs, as an exact corollary
    of the uniform inequality in the paper. In fact the margin exceeds 0.431. -/
theorem margin (d : ℝ) (hd : 4 ≤ d) :
    306 / 1000 < (d - 2) * (d - 3) / 2 + 153 / 1000 * (d - 2) -
      d * max ((√d - √2) ^ 2 / 2) ((√d - 1) ^ 2 / 2 - 1 / 2) := by
  have h := Discount.large_degree d hd
  have hs := Real.sq_sqrt (by linarith : 0 ≤ d)
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (√d - √2) ^ 2 / 2 = (d + 2) / 2 - √(2 * d) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hf : (√d - 1) ^ 2 / 2 - 1 / 2 = d / 2 - √d := by nlinarith
  rw [he, hf, max_comm]
  linarith

end
end Bicyclic
