module
public import Minimum

/-! Combinatorics of the degree cuts, including parity and positivity. -/
@[expose] public section
namespace P8
open SimpleGraph Finset Real Bicyclic
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def arcs (f : Fin n → Fin n → ℕ) :=
  ∑ u, ∑ v ∈ G.neighborFinset u, f u v

theorem reverse_arcs (f : Fin n → Fin n → ℕ) :
    arcs G (fun u v => f v u) = arcs G f := by
  simp only [arcs, neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [G.adj_comm j i]

def jump (l i j : ℕ) : ℕ := if l ≤ i ∧ j < l then 1 else 0
def cross (l : ℕ) := arcs G fun u v => jump l (G.degree u) (G.degree v)
def delta (l i j : ℕ) : ℝ := (jump l i j : ℝ) + jump l j i

theorem cross_edges (l : ℕ) : edges G (delta l) = cross G l := by
  have h := reverse_arcs G fun u v => jump l (G.degree u) (G.degree v)
  unfold arcs at h
  unfold edges delta cross arcs
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [sum_add_distrib, Nat.cast_sum]
  have he := congrArg (Nat.cast : ℕ → ℝ) h
  simp only [Nat.cast_sum] at he
  rw [he]
  ring

omit [DecidableRel G.Adj] in
theorem closed_reachable {p : Fin n → Prop}
    (hc : ∀ u v, G.Adj u v → p u → p v) {u v : Fin n}
    (hr : G.Reachable u v) (hu : p u) : p v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (hc _ _ h hu)

theorem no_leaf_pair (hc : G.Connected) (hn : 4 ≤ n) (u v : Fin n)
    (h : G.Adj u v) (hu : G.degree u = 1) (hv : G.degree v = 1) : False := by
  have ho : ∀ a b, G.Adj a b → (a = u ∨ a = v) → b = u ∨ b = v := by
    intro a b hab ha
    rcases ha with rfl | rfl
    · exact .inr ((degree_eq_one_iff_existsUnique_adj.mp hu).unique hab h)
    · exact .inl ((degree_eq_one_iff_existsUnique_adj.mp hv).unique hab h.symm)
  have hs : (univ : Finset (Fin n)) ⊆ {u,v} := by
    intro x _
    have hh := closed_reachable G (p := fun a => a = u ∨ a = v) ho (hc u x) (.inl rfl)
    simpa using hh
  have le := card_le_card hs
  rw [card_univ, Fintype.card_fin, card_pair h.ne] at le
  omega

theorem cross_pos (hc : G.Connected) (l : ℕ) {u v : Fin n}
    (hu : l ≤ G.degree u) (hv : G.degree v < l) : 0 < cross G l := by
  by_contra! hh
  have cp : ∀ a b, G.Adj a b → l ≤ G.degree a → l ≤ G.degree b := by
    intro a b hab ha
    by_contra! hb
    have pos : 0 < cross G l := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, mem_univ _, ?_⟩
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, (G.mem_neighborFinset _ _).mpr hab, ?_⟩
      simp [jump, ha, hb]
    exact hh.not_gt pos
  exact hv.not_ge (closed_reachable G (p := fun a => l ≤ G.degree a) cp (hc u v) hu)

def Hset := univ.filter (fun u => 3 ≤ G.degree u)
def leaves := (univ.filter (fun u => G.degree u = 1)).card

theorem leaves_sum : total G leaf = (leaves G : ℝ) := by
  simp [leaf, total, leaves]

def within (u v : Fin n) : ℕ := if 3 ≤ G.degree u ∧ 3 ≤ G.degree v then 1 else 0

theorem inside_even : ∃ e, arcs G (within G) = 2 * e := by
  let f := fun u v => if u < v then within G u v else 0
  refine ⟨arcs G f, ?_⟩
  rw [two_mul]
  have h := reverse_arcs G f
  conv_rhs => lhs; rw [← h]
  simp only [arcs, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
  have hn := ((G.mem_neighborFinset _ _).mp hv).ne
  unfold f within
  split_ifs <;> omega

theorem inside_le :
    arcs G (within G) ≤ (Hset G).card * ((Hset G).card - 1) := by
  have id : arcs G (within G) =
      ∑ u ∈ Hset G, ((G.neighborFinset u) ∩ Hset G).card := by
    unfold arcs Hset
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : 3 ≤ G.degree u
    · simp [within, h, inter_filter]
    · simp [within, h]
  rw [id]
  calc
    _ ≤ ∑ _u ∈ Hset G, ((Hset G).card - 1) := by
      refine sum_le_sum fun u hu => ?_
      rw [← card_erase_of_mem hu]
      apply card_le_card
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h₁).ne.symm,h₂⟩
    _ = _ := by simp

theorem balance (hp : ∀ v, 1 ≤ G.degree v) (k : ℕ) (hk : 2 ≤ k)
    (hm : G.edgeFinset.card + 1 = n + k) :
    cross G 3 + arcs G (within G) = 2 * (Hset G).card + 2 * (k - 1) + leaves G ∧
    (Hset G).card ≤ 2 * (k - 1) + leaves G := by
  have id : cross G 3 + arcs G (within G) = ∑ u ∈ Hset G, G.degree u := by
    unfold cross arcs Hset
    rw [← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    by_cases h : 3 ≤ G.degree u
    · rw [ite_eq_left h, ← card_neighborFinset_eq_degree,
        show (G.neighborFinset u).card = ∑ _v ∈ G.neighborFinset u, 1 by simp]
      refine sum_congr rfl fun v _ => ?_
      simp only [jump, within]
      split_ifs <;> omega
    · simp [jump, within, h]
  have eq : (∑ u ∈ Hset G, G.degree u) + 2 * n =
      (∑ u, G.degree u) + 2 * (Hset G).card + leaves G := by
    have ct (s : Finset (Fin n)) : 2 * s.card = ∑ _u ∈ s, 2 := by simp [mul_comm]
    have all : 2 * n = ∑ _u : Fin n, 2 := by simp [mul_comm]
    have one : leaves G = ∑ u : Fin n, if G.degree u = 1 then 1 else 0 := by simp [leaves]
    rw [one, ct, all]
    unfold Hset
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have := hp u
    split_ifs <;> omega
  have hhh : 3 * (Hset G).card ≤ ∑ u ∈ Hset G, G.degree u := by
    calc
      _ = ∑ _u ∈ Hset G, 3 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp hi).2
  rw [G.sum_degrees_eq_twice_card_edges] at eq
  omega

def need (n k : ℕ) : ℕ :=
  if n = 2 * k - 2 then 0 else if k = 2 then 4 else 2

theorem low_vertex (k : ℕ) (hn : 2 * k - 2 ≤ n)
    (hm : G.edgeFinset.card + 1 = n + k) (hne : 0 < n) : ∃ v, G.degree v < 4 := by
  by_contra! h
  have h₁ := sum_le_sum (s := univ) (fun v _ => h v)
  rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h₁
  omega

theorem cuts_ge (hc : G.Connected) (k : ℕ) (hk : 2 ≤ k) (hn : max 4 (2 * k - 2) ≤ n)
    (hm : G.edgeFinset.card + 1 = n + k) :
    need n k ≤ leaves G + cross G 3 := by
  unfold need
  split
  · omega
  rename_i hne
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hp : ∀ v, 1 ≤ G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  obtain ⟨id, hh⟩ := balance G hp k hk hm
  obtain ⟨e, he⟩ := inside_even G
  have hl := inside_le G
  have hu : ∃ v, 3 ≤ G.degree v := by
    by_contra! h
    have h₁ := sum_le_sum (s := univ) (fun v _ => show G.degree v ≤ 2 from Nat.le_of_lt_succ (h v))
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h₁
    omega
  have hv : ∃ v, G.degree v < 3 := by
    by_contra! h
    have h₁ := sum_le_sum (s := univ) (fun v _ => h v)
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h₁
    omega
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have hc₃ := cross_pos G hc 3 hu hv
  have hne' : 0 < (Hset G).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  exact cut_bound k _ _ (Hset G).card e hk hc₃ hne' hh (by omega) (by omega)

end
end P8
