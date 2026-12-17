module
public import Proofs.logarithmic_prime_bound
public import Proofs.prime_log_sum_bound
public import Proofs.smooth_cutoff_kernel_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve.filtration_index_bounds
open entropy_decomposition_determinant

private theorem filtration_monotone_index {g : Parameters} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.scaled_indicator i) (hμ' : μ' ∈ g.scaled_indicator j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_pos_x.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.h_eta_pos_3.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem interval_existence {g : Parameters} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.scaled_indicator i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.beta_pos_x).mpr hμ)) g.h_eta_pos_3
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have nonvanishing_log_representation : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.h_eta_pos_3.ne']
  have mu_exp_bound : μ = g.β * Real.exp (x * g.η) := by
    rw [← nonvanishing_log_representation, Real.exp_log (div_pos (g.beta_pos_x.trans hμ) g.beta_pos_x)]; field_simp [g.beta_pos_x.ne']
  simp only [Parameters.scaled_indicator, Set.mem_Ioc, hcast]
  constructor
  · rw [mu_exp_bound]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.h_eta_pos_3)) g.beta_pos_x
  · rw [mu_exp_bound]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.h_eta_pos_3.le))
      g.beta_pos_x.le
    linarith

private theorem filtration_index_agrees {g : Parameters} {L : ℕ} (t : flat_sequence g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.scaled_indicator i) : t.flat_sequence_weight μ = t.amf_construction i := by
  unfold flat_sequence.flat_sequence_weight
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.scaled_indicator j := fun hj =>
        hji (le_antisymm (filtration_monotone_index hj hμ le_rfl) (filtration_monotone_index hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.scaled_indicator j := fun hmem => by
      have := le_antisymm (filtration_monotone_index hmem hμ le_rfl) (filtration_monotone_index hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem filtration_index_exists {g : Parameters} {L : ℕ} (t : flat_sequence g L) (μ : ℝ) :
    ∃ i : ℕ, t.flat_sequence_weight μ = t.amf_construction i ∧ (g.β < μ → μ ∈ g.scaled_indicator i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [flat_sequence.flat_sequence_weight, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := interval_existence (not_le.mp hβ)
    exact ⟨i, filtration_index_agrees t (not_le.mp hβ) hi, fun _ => hi⟩

theorem filtration_index_antitone {g : Parameters} {L : ℕ} (t : flat_sequence g L) : Antitone t.flat_sequence_weight := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := filtration_index_exists t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.flat_sequence_weight μ = t.amf_construction 0 by simp [flat_sequence.flat_sequence_weight, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := interval_existence hβ'
    rw [filtration_index_agrees t hβ' hi]
    exact_mod_cast t.anti (filtration_monotone_index hi (hj' (hβ'.trans_le h)) h)

theorem filtration_index_bounded {g : Parameters} {L : ℕ} (t : flat_sequence g L) (μ : ℝ) :
    0 ≤ t.flat_sequence_weight μ ∧ t.flat_sequence_weight μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := filtration_index_exists t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem filtration_index_zero_below_threshold {g : Parameters} {L : ℕ} (t : flat_sequence g L) {commuting_subalgebra_def : ℕ} (htA : commuting_subalgebra_def < g.K)
    (h0 : ∀ i, commuting_subalgebra_def ≤ i → t.amf_construction i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.flat_sequence_weight μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.h_eta_pos_3)
    nlinarith [g.beta_pos_x]
  obtain ⟨i, hi⟩ := interval_existence hβ
  rw [filtration_index_agrees t hβ hi]
  have norm_inv_two_i_complex_le_one := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans norm_inv_two_i_complex_le_one
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.beta_pos_x
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.h_eta_pos_3
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem prime_log_sum_bound_filtration_index_bounds (N : ℕ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (chebyshev_log_sum_upper_bound (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (prime_log_over_p_sum_bound one_point_weighted_sum_probabilistic_independence_bounds)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem weighted_prime_sum_inequality {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (coord_i_le_k_sq : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integrated_cutoff_function (m ^ 2 / p) / m ^ 2 - integrated_cutoff_function (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (integrated_cutoff_function (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integrated_cutoff_function (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integrated_cutoff_function with kappa_def
  set N := ⌈8 * c * m⌉₊ with hN
  have exponential_inverse_for_level_two : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_j_bound_2 := weighted_prime_sum_bound_additive_combinatorics_sieve (κ := κ)
    (fun y hy => ⟨antiderivative_nonneg hy.le, integrated_cutoff_bounded_by_log_plus_four hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (antiderivative_nonneg (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (antiderivative_nonneg (by positivity)) exponential_inverse_for_level_two.le)
  linarith


end additive_combinatorics_sieve.filtration_index_bounds
