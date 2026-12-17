module
public import Proofs.galois_field_decomposition
public import Proofs.galois_field_major_prop
public import Proofs.galois_field_approximation_2
public import Proofs.galois_field_sieve
public import Proofs.field_sieve_main_hypothesis
public import Proofs.galois_field_log_bound
public import Proofs.stochastic_matrix_bounds
public import Proofs.covering_contraction_bounds
public import Proofs.sieve_cone_vector_bounds
public import Proofs.compression_existence
public import Proofs.additive_sieve_weight_ratio
public import Proofs.additive_combinatorics_sieve_8
public import Proofs.sieve_quality_invariants

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem field_properties_combine (hL : prime_detection_prop L) (hP : galois_field_major_prop L) (hR : main_prop_existence L) : galois_field_decomposition_property L := by
  obtain ⟨h_main_bound_5, h_kappa, shift_span_pair_third⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.galois_number_field_main_bound L hP
  obtain ⟨h_sieve_result, h_constants, theta_in_nonunits⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_sieve_result L hL hP hR
  have hκ : 10 ≤ max h_main_bound_5 h_sieve_result := le_trans h_kappa (le_max_left _ _)
  obtain ⟨c, c', hc, sieve_card_bound⟩ := main_compression_existence_additive_combinatorics_sieve (max h_main_bound_5 h_sieve_result) hκ
  have abs_norm_pos_4 : 0 < (c' + 1) * max h_main_bound_5 h_sieve_result := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have h_ext_result : c' ≤ (c' + 1) * max h_main_bound_5 h_sieve_result :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * max h_main_bound_5 h_sieve_result, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp preservation hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ h_inv_n_pos pos_def_preserved of_target_result h_hypothesis_4 h_intro_102 h_log_y_eq h_p_adic_exp h_continuous hη
    vr j₀ wd M a coord_i_le_k_sq htop hT
  obtain ⟨h_witness_30, -, h_obtained_component, -⟩ := h_hypothesis_4
  have neg_one_mem_n : 1 ≤ m := le_trans abs_norm_pos_4 preservation
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast neg_one_mem_n
  have unitary_inverse_product : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * max h_main_bound_5 h_sieve_result) := pow_le_pow_right₀ hm1 h_ext_result
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have parameter_constraints_main : parameter_constraints_main_result_estimates c' sc g := parameter_constraints_main_result_estimates.mono h_ext_result h_witness_30
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans parameter_constraints_main.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * max h_main_bound_5 h_sieve_result) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one h_product_ge_one) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_product_ge_one h_ext_result) hy.le).trans hyx
  have h_analytic_minor : c' ≤ m := h_ext_result.trans preservation
  have eta_bound : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) unitary_inverse_product)
  have h_mc_le_vr : (m : ℝ) ^ c' ≤ vr := unitary_inverse_product.trans coord_i_le_k_sq
  have hT' : (m : ℝ) ^ c' ≤ sc.T := unitary_inverse_product.trans hT
  obtain ⟨h, k, S, G, cone_element_from_finset, det_diophantine, hτ, he, h_cone_property, cone_membership⟩ :=
    sieve_card_bound m ℓ sc g Lp h_analytic_minor hℓ hn of_target_result parameter_constraints_main h_log_y_eq h_p_adic_exp h_continuous eta_bound h_mc_le_vr htop hT'
  change parameter_constraints_structure_additive_combinatorics_sieve (max h_main_bound_5 h_sieve_result) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at cone_element_from_finset
  have hS1 : (1 : ℝ) ≤ S := cone_element_from_finset.S_lower_bound
  have hSK : S ^ max h_main_bound_5 h_sieve_result ≤ sc.T ^ ((c' + 1) * max h_main_bound_5 h_sieve_result) := by
    calc S ^ max h_main_bound_5 h_sieve_result ≤ (S ^ 3) ^ max h_main_bound_5 h_sieve_result :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ max h_main_bound_5 h_sieve_result := pow_le_pow_left₀ (by positivity) det_diophantine _
      _ = (m : ℝ) ^ (c' * max h_main_bound_5 h_sieve_result) := by rw [← pow_mul]
      _ ≤ (m : ℝ) ^ ((c' + 1) * max h_main_bound_5 h_sieve_result) := pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ sc.T := hT
      _ ≤ sc.T ^ ((c' + 1) * max h_main_bound_5 h_sieve_result) := le_self_pow₀ analytic_approx_3 abs_norm_pos_4.ne'
  have h_map_eq_lift : w.main_hypothesis_bundle_field_sieve_construction (max h_main_bound_5 h_sieve_result) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨cone_element_from_finset, main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) h_obtained_component, h_intro_102⟩
  have bounded_integer_systems := h_map_eq_lift.mono h_kappa (le_max_left _ _)
  have mono_bound := h_map_eq_lift.mono h_constants (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := parameter_constraints_main.2.2.2.2.2.2.1
  have h_le_y_prime : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := of_target_result.trans_eq (congrArg (fun t => 4 * t) hlo)
  have h_one_le_pow_19 := cone_element_from_finset.m_lower_bound
  have exponential_inverse_for_level_two : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
    exact_mod_cast this
  have h_wd_eq := cone_element_from_finset.wd_pos
  have floor_log_pos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h_one_le_pow_19
  have h_a_pos : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have m_pos_x : 0 < (m : ℝ) * wd := by positivity
  have hj := parameter_constraints_structure_additive_combinatorics_sieve.g_pos g Lp
  have cone_element := cone_element_from_finset.ell_lower_bound_2
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have h_special_point : bump_function_properties_additive_combinatorics_sieve (1 / 20) (def_additive_combinatorics_sieve_2 (200 * ℓ) (1 / 20)) :=
    property_of_composition (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := cone_element_from_finset.top_le; linarith
  obtain ⟨iA, commuting_subalgebra_def, hE⟩ := exponential_sum_estimate (A := 2 ^ h) (m := m) (j₀ := g.beta_times_exponential Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) h_special_point g Nat.one_le_two_pow exponential_inverse_for_level_two hj cone_element_from_finset.wd_times_m_bound
    cone_element_from_finset.eight_m_wd_le_m_sq_wd cone_element_from_finset.beta_le_div_three hK cone_element_from_finset.eta_bound_5
  have h_one_le_pow_6 : good_configuration_additive_combinatorics_sieve g Lp m h ℓ wd iA commuting_subalgebra_def := hE
  have h_intro_var_9 := cone_element_from_finset.m_ge_condition h_one_le_pow_6.1
  set A := 2 ^ h with ha_def_2
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η) / ((m : ℝ) ^ 2 * wd) with h_r_le_r_prime
  simp only [M, a]
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans cone_element (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (fin_prod_sum_reindex (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => commuting_subalgebra_def (finProdFinEquiv.symm x).1,
    fun x => depth_ratio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, sieve_weight_ratio m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha_def_2]; positivity
  · exact cone_element_from_finset.two_pow_h_sq_le_S_cubed.trans (det_diophantine.trans unitary_inverse_product)
  · have hk := (sieve_bound_two_sided h_intro_var_9).1
    have nonvanishing_log_representation := cone_element_from_finset.log_m_le_ell_pow_c norm_inv_two_complex_le_one
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left floor_log_pos.le (by positivity) nonvanishing_log_representation
      _ ≤ sieve_weight_ratio m := hk
  · exact (sieve_bound_two_sided h_intro_var_9).2
  · intro x
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := h_intro_var_9.mem_ultraproduct_valuation_ring_iff _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, norm_inv_two_real_le_one, ?_, h_intro_var_9.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [construction_n_equals_target h_intro_var_9 (finProdFinEquiv.symm x).1.isLt]
    exact bounded_by_2m h_intro_var_9 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact h_intro_var_9.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact counting_function_equals_one h_intro_var_9 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := h_intro_var_9.tiles _ (finProdFinEquiv.symm x).1.isLt
    show tile_count_sequence g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (commuting_subalgebra_def (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold tile_count_sequence
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := h_one_le_pow_6.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_eta_le_50_49 g
    have c_ge_thirty : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left c_ge_thirty m_pos_x.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right c_ge_thirty m_pos_x.le
      linarith
  · intro x
    exact measurable_additive_combinatorics_sieve_2 h_intro_var_9 _ _
  · intro x μ hμ
    have hμ' : g.beta_times_exponential Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := bounds_additive_combinatorics_sieve_2 h_intro_var_9 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left m_pos_x.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact monotone_approx_x h_intro_var_9 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact mu_times_monotone h_intro_var_9 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact upper_bound_by_construction h_intro_var_9 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.beta_times_exponential Lp ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * depth_ratio m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => depth_ratio m A wd (rr α) a (rr α * μ))]
        have h1 := lower_bound_on_sum_additive_combinatorics_sieve h_intro_var_9 α.isLt hμ'
        obtain ⟨hr1, norm_inv_two_real_le_one⟩ := h_intro_var_9.mem_ultraproduct_valuation_ring_iff _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_poly_coeff_nonneg])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * depth_ratio m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * depth_ratio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (fin_prod_sum_reindex (fun p => rr p.1 * depth_ratio m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (make_tile h_intro_var_9 α a α.isLt).flat_sequence_weight (rr α * μ) ≤
          (A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (make_tile h_intro_var_9 α a α.isLt).flat_sequence_weight (rr α * μ))]
        have h1 := upper_bound_on_sieve_weighted_sum h_intro_var_9 α.isLt hμ'
        obtain ⟨hr1, norm_inv_two_real_le_one⟩ := h_intro_var_9.mem_ultraproduct_valuation_ring_iff _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).flat_sequence_weight (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (make_tile h_intro_var_9 α a α.isLt).flat_sequence_weight (rr α * μ) :=
            fin_prod_sum_reindex (fun p => rr p.1 * (make_tile h_intro_var_9 p.1 p.2 p.1.isLt).flat_sequence_weight (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * sieve_weight_ratio m * smooth_cutoff_kernel (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_poly_coeff_nonneg])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((make_tile h_intro_var_9 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * sieve_weight_ratio m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((make_tile h_intro_var_9 α a α.isLt).n : ℝ) = composite_parameter_function m A k a := fun a => by
        rw [construction_n_equals_target h_intro_var_9]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (composite_parameter_function m A k a : ℝ))]
      have h1 := sum_bound_additive_combinatorics_sieve h_intro_var_9
      obtain ⟨hr1, norm_inv_two_real_le_one⟩ := h_intro_var_9.mem_ultraproduct_valuation_ring_iff _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * sieve_weight_ratio m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * sieve_weight_ratio m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((make_tile h_intro_var_9 α a α.isLt).n : ℝ) :=
          fin_prod_sum_reindex (fun p => rr p.1 * ((make_tile h_intro_var_9 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * sieve_weight_ratio m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * sieve_weight_ratio m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_poly_coeff_nonneg])
  · intro proj_to_j_ne h_beta_le_b rho_image_in_ball _ int_vec_to_rat h_choose_property h_hgq hgq approx_condition JB
    have h_val_le_one_2 := hmono _ _ (Nat.cast_nonneg _) h_choose_property
    have house_one_le_one_house_function_and_theta_polynomials := cone_element_from_finset.one_le_four_m_sq_wd_S
    have pow_ineq := four_200ell_pow_le_ell_pow_c cone_element (le_max_left h_main_bound_5 h_sieve_result) hκ hc
    have h_pow_le_14 := four_200ell_pow_le_ell_pow_c cone_element (le_max_right h_main_bound_5 h_sieve_result) hκ hc
    constructor
    · have h_det_norm_lower_bound : ∀ x : Fin (A * A), sieving_condition_additive_combinatorics_sieve h_main_bound_5 sc.ω m ℓ S wd 1 (int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (cone_membership _ (by exact_mod_cast hmono _ _ (by positivity) h1) ?_).mono (le_max_left _ _) house_one_le_one_house_function_and_theta_polynomials
        have h2' : ((int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ rho_image_in_ball := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans h_hgq
      have exp_nilpotent_intertiner : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (h_main_bound_5 + 3)) ≤ ((int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (h_main_bound_5 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_main_bound_5 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have not_indep_x : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [construction_n_equals_target h_intro_var_9, construction_n_equals_target h_intro_var_9, hxx']
      have hPa := shift_span_pair_third w sc.ω proj_to_j_ne g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA commuting_subalgebra_def finProdFinEquiv.symm
        (fun x => int_vec_to_rat (make_tile h_intro_var_9 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) bounded_integer_systems h_one_le_pow_6 hω₁ hn₁ (h_inv_n_pos.trans hlo) (by rw [pos_def_preserved]; exact h_le_y_prime)
        (by rw [hT₁]; exact det_diophantine.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) h_det_norm_lower_bound exp_nilpotent_intertiner not_indep_x approx_condition
      intro X hX
      refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) (hPa X hX) (det_diophantine.trans unitary_inverse_product) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← h_intro_var_9.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (h_main_bound_5 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (h_main_bound_5 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left pow_ineq (mul_nonneg (Nat.cast_nonneg _) h_a_pos.le)
    · have h_det_norm_lower_bound := (h_cone_property rho_image_in_ball h_val_le_one_2 h_hgq).mono (le_max_right _ _) house_one_le_one_house_function_and_theta_polynomials
      have hPb := theta_in_nonunits w sc.ω h_beta_le_b g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA commuting_subalgebra_def rr h_intro_var_9 finProdFinEquiv.symm rho_image_in_ball mono_bound h_one_le_pow_6
        rfl hn hlo h_le_y_prime (det_diophantine.trans hT') hτ he h_det_norm_lower_bound JB
      intro X hX
      refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) (hPb X hX) (det_diophantine.trans unitary_inverse_product) ?_ le_rfl
      rw [Fintype.card_fin]
      have h_log_height_nonneg_3 : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_sieve_result + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (h_sieve_result + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (h_sieve_result + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) h_log_height_nonneg_3
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left h_pow_le_14 h_log_height_nonneg_3

end additive_combinatorics_sieve.Field.field_galois_approximation
