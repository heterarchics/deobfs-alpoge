module

public import Proofs.size_index_type_instances

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

structure sub_probability_distribution (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

def row_marginal_entropy (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem sub_probability_distribution.stochastic_matrix_nonneg (h : sub_probability_distribution v π) (r : ρ) : 0 ≤ ∑ i, π r i :=
  sum_nonneg fun i _ => h.nonneg r i

theorem sub_probability_distribution.stochastic_matrix_row_sum_le_one (h : sub_probability_distribution v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  (single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.stochastic_matrix_nonneg r) (mem_univ r)).trans
    h.total.le

theorem sub_probability_distribution.entry_le_one (h : sub_probability_distribution v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.stochastic_matrix_row_sum_le_one r)

theorem sub_probability_distribution.stochastic_matrix_weighted_sum_bound (h : sub_probability_distribution v π) (β : κ → ℝ) :
    ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 :=
    (sum_le_sum fun r _ => single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans h.total.le
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (β i)) h0,
    mul_le_of_le_one_left (abs_nonneg (β i)) h1]

theorem sub_probability_distribution.optimal_upper_bound (h : sub_probability_distribution v π) :
    entropy_like_sum v π - row_marginal_entropy π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  unfold entropy_like_sum row_marginal_entropy
  rw [← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have := Real.negMulLog_nonneg (h.stochastic_matrix_nonneg r) (h.stochastic_matrix_row_sum_le_one r)
  have key : ∀ i (x : ℝ), π r i * x + Real.negMulLog (π r i) ≤ |x| + 1 := fun i x => by
    have := Real.negMulLog_le_one_sub_self (h.nonneg r i)
    have := mul_le_mul_of_nonneg_left (le_abs_self x) (h.nonneg r i)
    have := mul_le_of_le_one_left (abs_nonneg x) (h.entry_le_one r i)
    linarith [h.nonneg r i]
  linarith [sum_le_sum fun i (_ : i ∈ univ) => key i (Real.log |(v r i : ℝ)|)]

theorem max_entropy_implies_uniform {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) :
    Fintype.card ρ * ν r = 1 := by
  by_contra kernel_nonzero_2
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨r⟩)
  have e : Real.negMulLog (Fintype.card ρ) = -Fintype.card ρ * Real.log (Fintype.card ρ) := rfl
  have hlt := sum_lt_sum
    (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
    ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) kernel_nonzero_2⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1,
    sum_const, card_univ, nsmul_eq_mul] at hlt
  linarith [mul_le_mul_of_nonneg_left h hb.le]

theorem entropy_defect_scaling (h : sub_probability_distribution v π) (b : ℝ) :
    entropy_like_sum v (fun r i => b * π r i) = b * (entropy_like_sum v π - Real.log b) := by
  simp only [entropy_like_sum, Real.negMulLog_mul]
  simp only [Real.negMulLog, mul_assoc, sum_add_distrib, ← sum_mul, ← mul_sum, h.total]
  ring

theorem ultrafilter_limit_stochastic_matrix (u : Ultrafilter α) {π : α → ρ → κ → ℝ}
    (h : ∀ᶠ p in u, sub_probability_distribution v (π p)) : ∃ π₀, sub_probability_distribution v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  have hI : ∀ᶠ p in u, π p ∈ Set.Icc 0 1 :=
    h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.entry_le_one r i⟩
  obtain ⟨x, hx, ht⟩ :=
    (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds' (u.map π) hI
  have hc : ∀ r i, Tendsto (fun p => π p r i) u (𝓝 (x r i)) := fun r i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht r) i
  refine ⟨x, ⟨hx.1, fun r i boolean_component_weight => tendsto_nhds_unique (hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i boolean_component_weight).symm)), tendsto_nhds_unique
    (tendsto_finsetSum univ fun r _ => tendsto_finsetSum univ fun i _ => hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))⟩, ht⟩

theorem ultrafilter_limit_entropy_convergence (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ}
    (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, sub_probability_distribution v (π p) ∧ L p * (Real.log (Fintype.card ρ) - row_marginal_entropy (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, doubly_stochastic_support v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (entropy_like_sum v (π p) - row_marginal_entropy (π p))) u
        (𝓝 (entropy_like_sum v w)) := by
  obtain ⟨π₀, hj, ht⟩ := ultrafilter_limit_stochastic_matrix u (h.mono fun p hp => hp.1)
  have hb : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  have hle : Real.log (Fintype.card ρ) ≤ row_marginal_entropy π₀ := by
    have := le_of_tendsto_of_tendsto (((by unfold row_marginal_entropy; fun_prop : Continuous
      fun f : ρ → κ → ℝ => Real.log (Fintype.card ρ) - row_marginal_entropy f).tendsto π₀).comp ht)
      ((tendsto_const_nhds (x := K)).div_atTop hL)
      ((h.and (hL.eventually_gt_atTop 0)).mono fun p hp => (le_div_iff₀' hp.2).2 hp.1.2)
    exact sub_nonpos.1 this
  have height_bound_bilinear := max_entropy_implies_uniform hj.stochastic_matrix_nonneg hj.total hle
  generalize hbc : (Fintype.card ρ : ℝ) = b at hb hle height_bound_bilinear ⊢
  have h_p_divides : b * row_marginal_entropy π₀ = b * Real.log b := by
    rw [row_marginal_entropy, mul_sum]
    calc _ = ∑ r : ρ, Real.log b := sum_congr rfl fun r _ => by
          have := Real.negMulLog_mul b (∑ i, π₀ r i)
          have e : Real.negMulLog b = -b * Real.log b := rfl
          rw [height_bound_bilinear r, Real.negMulLog_one] at this
          linear_combination -this - (∑ i, π₀ r i) * e + Real.log b * height_bound_bilinear r
      _ = _ := by simp [hbc]
  refine ⟨fun r i => b * π₀ r i, ⟨fun r i => mul_nonneg hb (hj.nonneg r i),
    fun r i boolean_component_weight => by simp [hj.supp r i boolean_component_weight], fun r => by simp only [← mul_sum]; exact height_bound_bilinear r,
    fun i => rfl⟩,
    fun i => ?_, ?_⟩
  · simp only [← mul_sum]
    exact ((by fun_prop : Continuous fun f : ρ → κ → ℝ => b * ∑ r, f r i).tendsto π₀).comp ht
  · rw [entropy_defect_scaling hj, mul_sub, ← h_p_divides, ← mul_sub]
    exact ((by unfold entropy_like_sum row_marginal_entropy; fun_prop : Continuous
      fun f : ρ → κ → ℝ => b * (entropy_like_sum v f - row_marginal_entropy f)).tendsto π₀).comp ht

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
