module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.field_sieve_approximation_2
public import Proofs.approximation_truncation
public import Proofs.weight_function_transfer
public import Proofs.field_condition_transfer
public import Proofs.fin_pair_coordinate_splitting
public import Proofs.sieve_majorant_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData additive_combinatorics_sieve.fiberwise_counting_bounds

namespace fiberwise_counting_bounds

section cone_approximation_exists
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
  {iA commuting_subalgebra_def : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem main_counting_bound_fiberwise_counting_bounds (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) (hE : good_configuration_additive_combinatorics_sieve g Lp m h ℓ wd iA commuting_subalgebra_def)
    (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (h_kappa3_lower : 10 ≤ κ₃) (h_kappa3_le_kappa : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w.main_hypothesis_bundle_field_sieve_construction κ₃ ω g Lp m h k Y ℓ S G wd → sieving_condition_additive_combinatorics_sieve κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.beta_times_exponential Lp / 2 * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
          (orbit_set_def (2 ^ h) α (weighted_average_with_threshold ((fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.beta_times_exponential Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, weighted_average_with_threshold ((fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.beta_times_exponential Lp / 2) j₁ j₂ μ) +
          g.beta_times_exponential Lp / 2 * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => zero_or_gamma_selector fun ν =>
                                                         (orbit_set_def (2 ^ h) (2 ^ h - 1 - ((sign_eq_eval x).1 : ℕ)) (lower_test_function g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hR1 := quadratic_fourier_bound.1
  have h_ultrafilter_growth := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth
  have hreg := hR1.main_hypothesis_implies_ultrafilter_growth
  have h_field_proj := hR1.kappa_lower_bound
  have h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m := hR1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have h_two_le_max : (2 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have exponential_inverse_for_level_two : 2 ≤ m := by exact_mod_cast h_two_le_max
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_one_le_l : (1 : ℝ) ≤ ℓ := by linarith [hR1.ell_lower_bound_2]
  have h_n0_lower : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_p_adic_exp : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_n0_lower (by omega)) hR1.power_bound_3
  have local_smoothness : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hR1.s_lower_bound_2
  have h_s_pow_le_wd : S ^ 10 ≤ wd := S_power_ten_le_wd hR1
  have h_nonneg_val_2 : 0 < wd := lt_of_lt_of_le (by positivity) h_s_pow_le_wd
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR1.infl_bound_via_A
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have exp_cancel : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have h_m_le_12 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have h_card_pos : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have h_card_le_s_2 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have h_find_spec_3 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := hR1.h_log_bound_17 P hP
    have h_last_bound_4 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have h_leq : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans h_leq) h_last_bound_4 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := local_smoothness
  have hj : 0 < g.beta_times_exponential Lp := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta
    exact mul_pos g.beta_pos_x (Real.exp_pos _)
  have h_j_invariant : g.beta_times_exponential Lp ≤ (m : ℝ) * wd := by
    calc g.beta_times_exponential Lp ≤ g.beta_times_exponential Lp * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hR1.h_eta_bound_5
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_nonneg_val_2.le hm1
  obtain ⟨hj₂, exp_nilpotent_intertiner⟩ := exp_bound_with_log_term h_two_le_max hj h_j_invariant
  have analytic_at_m : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have exp_log_threshold := exp_nilpotent_intertiner.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (def_additive_combinatorics_sieve_3 g Lp m ((m : ℝ) * wd)) (quadratic_fourier_bound.mono h_kappa3_lower h_kappa3_le_kappa)
    (counting_hypothesis_monotone hR1 h_kappa3_le_kappa (counting_exponent_reduction hR1 hq)) le_rfl hj₂ exp_log_threshold
  have hint := integral_bound_sieve_majorant_parameter_bounds exponential_inverse_for_level_two h_one_le_l h_nonneg_val_2 hj hE
  have h_val_relation : 0 ≤ ∫ μ, lower_test_function g Lp m ℓ wd μ :=
    integral_nonneg fun μ => (weight_function_range exponential_inverse_for_level_two h_one_le_l μ).1
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_log_pos_5 : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have house_pow_le_pow_house : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_n0_lower h_kappa3_le_kappa
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_n0_lower (by omega)
  have omega1_relation : 0 ≤ (m : ℝ) * wd := by positivity
  have h_e_eq_zero : 0 ≤ g.beta_times_exponential Lp / 2 * Real.exp (((def_additive_combinatorics_sieve_3 g Lp m ((m : ℝ) * wd) : ℝ) +
      ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have log_bound_2 : Real.log q * (∫ μ, lower_test_function g Lp m ℓ wd μ) +
      g.beta_times_exponential Lp / 2 * Real.exp (((def_additive_combinatorics_sieve_3 g Lp m ((m : ℝ) * wd) : ℝ) +
        ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, lower_test_function g Lp m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint h_val_relation (by positivity)
    have h2 := mul_le_mul exp_nilpotent_intertiner house_pow_le_pow_house (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have p_adic_instances := mul_le_mul_of_nonneg_left log_bound_2 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have h_m_pow_seven : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) local_smoothness)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) h_s_pow_le_wd)
  have h_w_c_inv_g : 1 ≤ wd := le_trans (one_le_pow₀ hm1) h_m_pow_seven
  have p_eq_maximal_ideal : (200 * ℓ) ^ κ ≤ m := hR1.power_bound_3
  have h_exp_bound_19 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := h_m_pow_seven.trans (le_self_pow₀ h_w_c_inv_g (by norm_num))
    have z_sub_x_ne_zero : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul exp_cancel (mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hR1.h_bound_5
  have h_reindex_eq_one : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) h_exp_bound_19
  have hmeas : ∀ α : ℕ, Measurable fun ν => (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal :=
    fun α => measurable_to_nnreal g Lp m (2 ^ h) α ℓ wd
  have padic_val_bound : ∀ (α : ℕ) μ, (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => to_nnreal_le_one _ _ _
  have H2 : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' H1 p_adic_instances le_rfl
  have iterate_stabilized : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) :=
    product_bound_from_log_condition le_rfl (fun α => hmeas α) (fun α => padic_val_bound α) hS1 h_card_pos (h_find_spec_3 1 (by omega))
  have ideal_generation_bounds : w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.height_shift_x (by omega) iterate_stabilized (H2 X hX)
  have h_iterate_stabilized : bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) :=
    product_bound_from_log_condition (by omega) (fun α => hmeas α) (fun α => padic_val_bound α) hS1 h_card_pos (h_find_spec_3 (2 * m) le_rfl)
  have bounded_degree_and_evaluation_matrix : w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine sieve_transfer_properties.type_equiv_reindexing Fin.revPerm (fun _ => rfl) h_iterate_stabilized (fun P _ α => ?_) ideal_generation_bounds
    have hα := α.isLt
    have h_degree_bound_32 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h_degree_bound_32]
  have minimal_prime_bounds := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_prod_le (w := w) h_ultrafilter_growth (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g Lp m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => h_reindex_eq_one)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h_exp_bound_19)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => measurable_bound_implies_property (by omega) (hmeas _) (padic_val_bound _))
    (fun _ P α d μ => le_one_sieve_majorant_parameter_bounds (padic_val_bound _) d μ)
    (quadratic_fourier_bound.counting_and_lower_bound hq quadratic_fourier_bound.product_bound_c_times_three_Q_pow_thirteen (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => bounded_degree_and_evaluation_matrix)
  have h_apply_10 : bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (lower_test_function g Lp m ℓ wd ν)).toNNReal) :=
    product_bound_from_log_condition (by omega) (fun y => hmeas _) (fun y => padic_val_bound _) hS1 h_card_le_s_2 (h_find_spec_3 (2 * m) le_rfl)
  have height_bounds_and_monotonicity := sieve_transfer_properties.type_equiv_reindexing sign_eq_eval.symm (q := fun _ => q) (fun _ => rfl) h_apply_10
    (a' := fun (_ : Nat.Primes) (x : σ) => zero_or_gamma_selector fun ν =>
      (orbit_set_def (2 ^ h) (2 ^ h - 1 - ((sign_eq_eval x).1 : ℕ)) (lower_test_function g Lp m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) minimal_prime_bounds
  refine main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' height_bounds_and_monotonicity (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end cone_approximation_exists

end fiberwise_counting_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation
