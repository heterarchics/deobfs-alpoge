module
public import Proofs.tiling_parameter_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open additive_combinatorics_sieve.CoefficientData

def sieve_weight_ratio (m : ℕ) : ℝ := four_times_b_plus_one (m_div_four_minus_one m) / (96 * six_log_four_b_plus_one (m_div_four_minus_one m))

private theorem bounds_additive_combinatorics_sieve_3 {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ four_times_b_plus_one (m_div_four_minus_one m) ∧ four_times_b_plus_one (m_div_four_minus_one m) ≤ m ∧ 3 * m ≤ 4 * four_times_b_plus_one (m_div_four_minus_one m) := by
  unfold four_times_b_plus_one m_div_four_minus_one
  omega

private theorem log_gt_one {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (four_times_b_plus_one (m_div_four_minus_one m)) := by
  have h12 : (12 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by exact_mod_cast (bounds_additive_combinatorics_sieve_3 hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem ge_one_additive_combinatorics_sieve_3 {m : ℕ} (hm : 12 ≤ m) : 1 ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := by
  unfold six_log_four_b_plus_one
  linarith [log_gt_one hm]

private theorem sieve_weight_nonneg {m : ℕ} (hm : 12 ≤ m) : 0 ≤ sieve_weight_ratio m := by
  unfold sieve_weight_ratio
  have := ge_one_additive_combinatorics_sieve_3 hm
  positivity

private theorem le_additive_combinatorics_sieve_3 (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ four_times_b_plus_one B₁) :
    threshold_time B₁ c μ ≤ four_times_b_plus_one B₁ := by
  unfold threshold_time count_above_threshold_depth_threshold_counting
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem sum_range_shift (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem ge_two_additive_combinatorics_sieve {m : ℕ} (hm : 12 ≤ m) : 2 ≤ m_div_four_minus_one m := by
  unfold m_div_four_minus_one; omega

private theorem real_bounds {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) ∧ (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by
  have h1 : 2 ≤ four_times_b_plus_one (m_div_four_minus_one m) := by unfold four_times_b_plus_one m_div_four_minus_one; omega
  have h2 : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by unfold four_times_b_plus_one m_div_four_minus_one; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem gt_one {m : ℕ} (hm : 12 ≤ m) : 1 < six_log_four_b_plus_one (m_div_four_minus_one m) := by
  unfold six_log_four_b_plus_one
  have h2 := (real_bounds hm).1
  have hl : Real.log 2 ≤ Real.log (four_times_b_plus_one (m_div_four_minus_one m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem partition_sets_disjoint_additive_combinatorics_sieve (g : Parameters) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.scaled_indicator i)
    (hj : x ∈ g.scaled_indicator j) : False := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.h_eta_pos_3.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.beta_pos_x.le
  linarith [hi.2, hj.1]

private theorem partition_sum_bound (g : Parameters) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.scaled_indicator i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.scaled_indicator i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.scaled_indicator i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.scaled_indicator j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact partition_sets_disjoint_additive_combinatorics_sieve g h' hxj hx
        · exact partition_sets_disjoint_additive_combinatorics_sieve g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : Parameters} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ} (h : tiling_hypotheses g L m A k wd r iA commuting_subalgebra_def)
include h

theorem sieve_bound_two_sided : (m : ℝ) / (2000 * Real.log m) ≤ sieve_weight_ratio m ∧ sieve_weight_ratio m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, im_lower_bound_relaxation⟩ := bounds_additive_combinatorics_sieve_3 hm
  have twelve_le_b_expr : (12 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by exact_mod_cast h12
  have h_int_structure : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by exact_mod_cast hle
  have h_lower_bound_22 : 3 * (m : ℝ) ≤ 4 * four_times_b_plus_one (m_div_four_minus_one m) := by exact_mod_cast im_lower_bound_relaxation
  have complexification_tensor_lift_2 := log_gt_one hm
  have h_valuation_comap : Real.log (four_times_b_plus_one (m_div_four_minus_one m)) ≤ Real.log m := Real.log_le_log (by linarith) h_int_structure
  have hm0 : (0 : ℝ) < m := by linarith
  unfold sieve_weight_ratio six_log_four_b_plus_one
  constructor
  · have h_log_decomposition : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (four_times_b_plus_one (m_div_four_minus_one m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h_lower_bound_22 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem lower_bound_on_sum_additive_combinatorics_sieve {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.beta_times_exponential L ≤ μ) :
    A * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, depth_ratio m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.cartan_matrix_positive_definite
  have monomial_in_a : (m : ℝ) ≤ A := by exact_mod_cast h.m_le_a
  have h_wd_eq := h.positivity_entropy_determinant_bounds
  have hr := h.mem_ultraproduct_valuation_ring_iff α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta; exact mul_pos g.beta_pos_x (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) h_wd_eq
  have hB := ge_two_additive_combinatorics_sieve hm
  have hM := real_bounds hm
  have sym_implies := gt_one hm
  have prime_ideal_preserved := depth_sum_approximation_error (B₁ := m_div_four_minus_one m) (A := A) hB (by have := h.cartan_matrix_positive_definite; omega) hy
  set M : ℝ := (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) with matrix_def_proof
  set Ω : ℝ := six_log_four_b_plus_one (m_div_four_minus_one m) with h_omega_3
  set G : ℝ := smooth_cutoff_kernel (μ / wd) with h_zero_2
  have log_height_bound_2 : ∀ a, depth_ratio m A wd (r α) a (r α * μ) =
      depth (four_times_b_plus_one (m_div_four_minus_one m)) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold depth_ratio
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [log_height_bound_2]
  rw [sum_range_shift (fun a => depth (four_times_b_plus_one (m_div_four_minus_one m)) (scaled_depth_param (m_div_four_minus_one m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (four_times_b_plus_one (m_div_four_minus_one m)) (scaled_depth_param (m_div_four_minus_one m) A a) (μ / wd) / (μ / wd) with h_s_def_3
  have exists_orthogonal_nilpotent_element : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (prime_ideal_preserved.trans exists_orthogonal_nilpotent_element)).1
    linarith
  have h_omega_ne_zero : 0 < Ω := by linarith
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by linarith
  have h_alg_map_injective_2 : (A : ℝ) / Ω ≤ A := div_le_self h_poly_coeff_nonneg.le sym_implies.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have graded_eigenvector_fixed : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : sieve_weight_ratio m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := graded_eigenvector_fixed.symm

theorem upper_bound_on_sieve_weighted_sum {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.beta_times_exponential L ≤ μ) :
    ∑ a ∈ Finset.range A, (make_tile h α a hα).flat_sequence_weight (r α * μ) ≤
      A * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + 100 * A := by
  classical
  set B₁ := m_div_four_minus_one m with h_b_eq
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [h_b_eq, m_div_four_minus_one]; omega
  have hmw : four_times_b_plus_one B₁ ≤ m := by simp only [h_b_eq, m_div_four_minus_one, four_times_b_plus_one]; omega
  have h_twelve_le : 12 ≤ four_times_b_plus_one B₁ := by simp only [h_b_eq, m_div_four_minus_one, four_times_b_plus_one]; omega
  have h_submodule_le : four_times_b_plus_one B₁ ≤ A := hmw.trans h.m_le_a
  have witt_map_in_graded_ideal : 1 ≤ six_log_four_b_plus_one B₁ := by
    unfold six_log_four_b_plus_one
    have h12 : (12 : ℝ) ≤ four_times_b_plus_one B₁ := by exact_mod_cast h_twelve_le
    have he : Real.exp 1 ≤ four_times_b_plus_one B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have sym_implies : 0 < six_log_four_b_plus_one B₁ := by linarith
  have hr := h.mem_ultraproduct_valuation_ring_iff α hα
  have finrank_pos_6 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have sieve_bound_2 : g.β ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have mu_pos : 0 < μ := by linarith
  have hxj : g.beta_times_exponential L < r α * μ := by nlinarith [hr.1]
  have h_last_7 : ¬ r α * μ ≤ g.β := by linarith
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by exact_mod_cast h.cartan_matrix_positive_definite
  have h_wd_eq := h.positivity_entropy_determinant_bounds
  have hypos : 0 < μ / wd := div_pos mu_pos h_wd_eq
  have h_min_spec : 0 ≤ smooth_cutoff_kernel (μ / wd) := piecewise_fn_nonneg hypos
  have h_implication_3 : smooth_cutoff_kernel (μ / wd) ≤ 4 := f_bounded_by_four hypos
  have h_m_ne_zero : (0 : ℝ) ≤ four_times_b_plus_one B₁ := Nat.cast_nonneg _
  have kappa_def : sieve_weight_ratio m = four_times_b_plus_one B₁ / (96 * six_log_four_b_plus_one B₁) := rfl
  have h_nonneg_expression : 0 ≤ sieve_weight_ratio m := by rw [kappa_def]; positivity
  have h_card_le_m_2 : sieve_weight_ratio m ≤ m / 96 := by
    rw [kappa_def]
    have h_four_b_le_m : (four_times_b_plus_one B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (four_times_b_plus_one B₁ : ℝ) / (96 * six_log_four_b_plus_one B₁) ≤ four_times_b_plus_one B₁ / 96 :=
          div_le_div_of_nonneg_left h_m_ne_zero (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have valuation_compat_2 : 0 ≤ A * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + 100 * A := by positivity
  simp only [flat_sequence.flat_sequence_weight, h_last_7, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine partition_sum_bound g valuation_compat_2 _ ?_
  intro i _ hxi
  have theta_ratio_zero := hxi
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at theta_ratio_zero
  have h_one_le_pow_10 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold Parameters.beta_times_exponential Parameters.exponential_eta at hxj
    linarith [theta_ratio_zero.2]
  have hft : ∀ a, ((make_tile h α a hα).amf_construction i : ℝ) = tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a i :=
    fun a => rfl
  simp only [hft, tile_count_sequence, not_lt.2 h_one_le_pow_10, ↓reduceIte, ← h_b_eq]
  by_cases is_match_at : i < commuting_subalgebra_def α
  · simp only [is_match_at, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos finrank_pos_6 h_wd_eq
    have h_yi_pos : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have fr_implies_property : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd finrank_pos_6.ne').symm
    have h_yi_le_mu_div_wd : yi ≤ μ / wd := by
      rw [fr_implies_property]; exact div_le_div_of_nonneg_right theta_ratio_zero.1.le hrw.le
    have filter_le_atTop_delta_kernel_encoding : μ / wd ≤ Real.exp g.η * yi := by
      rw [fr_implies_property, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact theta_ratio_zero.2
    have hmono := y_times_f_monotone h_yi_le_mu_div_wd
    simp only at hmono
    have coeff_zero_ne : smooth_cutoff_kernel yi ≤ Real.exp g.η * smooth_cutoff_kernel (μ / wd) := by
      have h3 : μ / wd * smooth_cutoff_kernel (μ / wd) ≤ Real.exp g.η * yi * smooth_cutoff_kernel (μ / wd) :=
        mul_le_mul_of_nonneg_right filter_le_atTop_delta_kernel_encoding h_min_spec
      have h4 : yi * smooth_cutoff_kernel yi ≤ yi * (Real.exp g.η * smooth_cutoff_kernel (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 h_yi_pos
    have exp_nilpotent_intertiner : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.eta_bound_5])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have cutoff_bound : smooth_cutoff_kernel yi ≤ smooth_cutoff_kernel (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * smooth_cutoff_kernel (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul exp_nilpotent_intertiner h_implication_3 h_min_spec (by linarith)
      nlinarith
    rw [sum_range_shift (fun a => (threshold_time B₁ (scaled_depth_param B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (sum_approximation_error_depth_threshold_counting hB₁ h_submodule_le h_yi_pos)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (threshold_time B₁ (scaled_depth_param B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / six_log_four_b_plus_one B₁ *
        (four_times_b_plus_one B₁ / 96 * smooth_cutoff_kernel yi + 7 * six_log_four_b_plus_one B₁ + 1) := by
      have e : S = A / six_log_four_b_plus_one B₁ * (six_log_four_b_plus_one B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / six_log_four_b_plus_one B₁ * (four_times_b_plus_one B₁ / 96 * smooth_cutoff_kernel yi + 7 * six_log_four_b_plus_one B₁ + 1) =
        A * sieve_weight_ratio m * smooth_cutoff_kernel yi + 7 * A + A / six_log_four_b_plus_one B₁ := by
      rw [kappa_def]; field_simp
    have e2 : (A : ℝ) / six_log_four_b_plus_one B₁ ≤ A := div_le_self h_poly_coeff_nonneg.le witt_map_in_graded_ideal
    have eventually_property_c_at_top : sieve_weight_ratio m * (8 * g.η) ≤ 1 := by
      have := h.h_tiling_bound
      calc sieve_weight_ratio m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right h_card_le_m_2 (by linarith)
        _ ≤ 1 := by nlinarith
    have bounded_height_and_index_main_implication : A * sieve_weight_ratio m * smooth_cutoff_kernel yi ≤
        A * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + A * (sieve_weight_ratio m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left cutoff_bound (mul_nonneg h_poly_coeff_nonneg.le h_nonneg_expression)
      linarith
    have nonzero_weight_existence_main_implication_chains_2 : A * (sieve_weight_ratio m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left eventually_property_c_at_top h_poly_coeff_nonneg.le
    linarith
  · simp only [is_match_at, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact valuation_compat_2

theorem sum_bound_additive_combinatorics_sieve : ∑ a ∈ Finset.range A, (composite_parameter_function m A k a : ℝ) ≤ 4 * A * sieve_weight_ratio m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := bounds_additive_combinatorics_sieve_3 hm
  have hB : 2 ≤ m_div_four_minus_one m := by unfold m_div_four_minus_one; omega
  have h_complexity_bound_6 : four_times_b_plus_one (m_div_four_minus_one m) ≤ A := hle.trans h.m_le_a
  have h_galois_orbit_map : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ A := by exact_mod_cast h_complexity_bound_6
  have sym_implies := ge_one_additive_combinatorics_sieve_3 hm
  have hκ := sieve_weight_nonneg hm
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by exact_mod_cast h.cartan_matrix_positive_definite
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with h_mu_def
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (composite_parameter_function m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (composite_parameter_function m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, composite_parameter_function, h_mu_def]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have rational_in_zmultiples_implies_zero : f 0 ≤ A := by
    have := le_additive_combinatorics_sieve_3 (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := sum_approximation_error_depth_threshold_counting hB h_complexity_bound_6 hμs
  have hG := f_bounded_by_four hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := six_log_four_b_plus_one (m_div_four_minus_one m) with h_omega_3
  have h_omega_ne_zero : 0 < Ω := by linarith
  have h_vanishes_2 : Ω / A * S ≤ four_times_b_plus_one (m_div_four_minus_one m) / 96 * smooth_cutoff_kernel μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have h_s_le_bound : S ≤ A * sieve_weight_ratio m * smooth_cutoff_kernel μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (four_times_b_plus_one (m_div_four_minus_one m) / 96 * smooth_cutoff_kernel μs + 7 * Ω + 1) =
        A * sieve_weight_ratio m * smooth_cutoff_kernel μs + 7 * A + A / Ω := by
      unfold sieve_weight_ratio
      rw [← h_omega_3]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h_vanishes_2 (by positivity)
  have h_alg_map_injective_2 : (A : ℝ) / Ω ≤ A := div_le_self h_poly_coeff_nonneg.le sym_implies
  have h_le_bound_3 : (A : ℝ) * sieve_weight_ratio m * smooth_cutoff_kernel μs ≤ A * sieve_weight_ratio m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end additive_combinatorics_sieve
