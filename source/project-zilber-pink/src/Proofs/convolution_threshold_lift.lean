module
public import Proofs.diophantine_approximation_majorant
public import Proofs.probabilistic_independence_4
public import Proofs.analytic_bound_estimates
public import Proofs.combinatorial_sieve_bound
public import Proofs.rational_scalar_approx
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

attribute [-instance] entropy_decomposition_determinant.measure_minkowski_constructions.instFactPrimeValNat_proofs

set_option maxHeartbeats 800000

theorem main_construction_data_additive_combinatorics_sieve.galois_transfer_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l η : ℝ) (q₁ dehydrate_polynomial : ℕ)
    [NeZero q₁] [NeZero dehydrate_polynomial] (U : ℝ → ℝ≥0) (X : saturation_set → ZMod q₁) (Y : saturation_set → ZMod dehydrate_polynomial)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    ultrafilter_growth_data ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ dehydrate_polynomial) →
    (dehydrate_polynomial : ℝ) * S ^ 40 ≤ q₁ → proper_analytic_action_data (pair_height_add X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.convolution_decomposition_under_partition P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.approximation_with_fixed_radius ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ dehydrate_polynomial _ _ U X Y f g hreg hL2 h_log_le_4 log_witness_bound hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_extra_49 h_intro_108 h_cc_nonzero h_exp_eta_le linear_le_tower h_weighted_homog_sum
    hq₁ h_root_exists h_galois_bound_4 hXY h_chi_mul_2 extension_defect hfg has_fderiv_series
  obtain ⟨h_height_bound_10, h_s_upper_bound, h_log_nonneg_28, h_pow_le_13⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_last_bound_4 : 0 < l := by linarith
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  have sum_subset_bound : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_algebra_map_mem_2 : L ≤ S := by linarith
  have alg_dep_matroid_closure : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have le_self_pow_2 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_large_prime : S ≤ l := le_self_pow_2.trans h_smooth_number_bound
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_log_le_self : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_weighted_homog_sum P₀ hP₀).2]
    exact (Real.log_le_log h_last_bound_4 h1).trans (log_witness_bound P₀ hP₀)
  have log_primes_bound : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (log_witness_bound P hP).trans h_algebra_map_mem_2
  have hn3 : ∀ v : Fin 3, degree_triple v ≤ 6 := by
    intro v; fin_cases v <;> simp [degree_triple]
  have evasion_condition : ∀ P : Nat.Primes, ∃ E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → proper_analytic_action_data (pair_height_add E₆ E') ∧
      Indep E' (pair_height_add (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) E₆) ∧
      probability_x (fun ω => E₆ ω ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω) +
        probability_x (fun ω => E' ω ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 Y) ω) + 12 * (dehydrate_polynomial : ℝ) / q₁ ≤ delta_i S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have h_card_bound_6 := (h_weighted_homog_sum P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_div_le_self : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_pow_le_pow_30 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have hq_inv : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_pow_le_q : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have p_pow_le_poly : (P : ℕ) ^ 1 ≤ dehydrate_polynomial := by
        have h1 := h_root_exists P hP
        have h2 : (P : ℝ) ≤ dehydrate_polynomial := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨wronskian_set, A', hu, hi, reduction_coordinate_height_dichotomy, h'⟩ := approximation_by_independent_modular_functions hXY ((P : ℕ) ^ 1) h_pow_le_q p_pow_le_poly
      have h_poly_pos_2 : (0 : ℝ) < dehydrate_polynomial := by
        have : (0 : ℕ) < dehydrate_polynomial := Nat.pos_of_ne_zero (NeZero.ne dehydrate_polynomial)
        exact_mod_cast this
      refine ⟨wronskian_set, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at reduction_coordinate_height_dichotomy h'
      exact main_distance_bound.bound_a_plus_b_plus_ratio h_height_bound_10 hq_inv h_poly_pos_2 reduction_coordinate_height_dichotomy h' (hq₁ P hP) (h_root_exists P hP) h_galois_bound_4
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using evasion_condition
  have box_theta_result : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U :=
    mod_p_independence_counting.bounded_log_product_bound (γ := fun _ => U) hS1 hS1 log_primes_bound fun _ _ => ⟨h_chi_mul_2, fun μ => by exact_mod_cast extension_defect μ⟩
  have almost_every : ∀ v : Fin 3, ∃ (y : w.A.M.F) (integrated_slice_measure : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ integrated_slice_measure P) ∧
      ∑ P ∈ ω.S, ω.w P * integrated_slice_measure P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → saturation_set → ZMod ((P : ℕ) ^ 1),
        valid_modular_assignment (delta_i S) E (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => ((degree_triple v : ℕ) : ℤ) * inv_apply_2 Y ω)) →
        dist (w.A.field_map P y) (w.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U) E) ≤ integrated_slice_measure P := by
    intro v
    have hV := has_fderiv_series (fun _ => coprimality_of_Z_up X fun ω => ((degree_triple v : ℕ) : ℤ) * inv_apply_2 Y ω)
      (mod_p_independence_counting.equidistributed_constant_extension (mod_p_independence_counting.single_update_comb_eq hXY _))
    have ht : chain_and_tails_property ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U)
        (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => ((degree_triple v : ℕ) : ℤ) * inv_apply_2 Y ω)) :=
      mod_p_independence_counting.global_from_local_counting box_theta_result (fun _ => mod_p_independence_counting.loc_of_scaled_pair hXY.1 _) fun P hP =>
        ⟨_, mod_p_independence_counting.mod_p_counting_bound hXY (hE P hP).1 (hE P hP).2.2 (degree_triple v) (hn3 v)⟩
    have h_red : ∀ P ∈ ω.S, ∀ E : Unit → saturation_set → ZMod ((P : ℕ) ^ 1), (proper_analytic_action_data fun o α => E α o) →
        p_adic_norm_formula (w.cone_module_from_family P 1 ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) P) E) ≤ √L := by
      intro P hP E trunc_error_bound_2
      have h := w.cone_norm_bound P (h_weighted_homog_sum P hP).1 (fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_chi_mul_2 ⟨1, extension_defect⟩) (ϱ := 1)
        (fun _ μ _ => by simp [zero_or_gamma_selector, extension_defect μ]) trunc_error_bound_2
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (log_witness_bound P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr complexification_tensor_lift_2
    have h_nu_not_mem : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.is_rat_trunc hreg ht he hν h_nu_not_mem h_red
  choose y integrated_slice_measure hyR rational_in_zmultiples_implies_zero hfe hfd using almost_every
  obtain ⟨h_r_ne_zero_3, hR'⟩ := main_distance_bound.sqrt_log_growth_bound (S := S) hL2 hS1 h_log_le_4
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with r'_def
  have opaque_theorem_in_namespace_Y : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.isRat_smul (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ h_last_bound_4.le] at h
  obtain ⟨differentiability_of_matrix_determinant, hap, hH, hp, hoff, h_approx_bound_22⟩ := mod_p_independence_counting.three_shear_matrices_properties
  have h_zero_locus_nonzero : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_s_upper_bound
  have h_scale_lower : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_s_upper_bound)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_minkowski_approx : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have log_4_le_3 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) h_last_bound_4.le
    push_cast
    nlinarith
  have h_nonneg_cont : L ^ c₀ ≤ l := (pow_le_pow_right₀ complexification_tensor_lift_2 (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans h_large_prime)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_nonneg_cont h_last_bound_4.le) h_last_bound_4.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have wronskian_valuation_bounds : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans h_pow_le_13
  obtain ⟨w₀, hw₀, hM⟩ := rational_approximation_distance_bound w.f_prime_additive ω h_scale_lower hδ hδ1 (fun v => mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v))
    differentiability_of_matrix_determinant hap hH hp hoff (by norm_num) h_minkowski_approx h_approx_bound_22 opaque_theorem_in_namespace_Y hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.isRat_smul hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (main_distance_bound.recursive_bound_chain hL2 linear_le_tower h_log_le_self h_r_ne_zero_3 hR')⟩
  have h_sum_bound_26 := main_distance_bound.linear_bound_by_power_seven (l := l) h_height_bound_10 h_algebra_map_mem_2 (by linarith) hR'
  have h_galois_bound : ∀ τ, delta_i S ≤ τ → ∀ P ∈ ω.S,
      valid_modular_assignment τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω))
          (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω))) := by
    intro τ hτ P hP
    have h := (mod_p_independence_counting.mod_p_counting_and_independence hXY (h_weighted_homog_sum P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using log_primes_bound P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact bounded_measurable_integrable_additive_combinatorics_sieve (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact bounded_measurable_integrable_additive_combinatorics_sieve (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, zero_or_gamma_selector] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : chain_and_tails_property ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω))
        (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω))) :=
    mod_p_independence_counting.global_from_local_counting hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact mod_p_independence_counting.loc_of_scaled_pair hXY.1 6
      · exact mod_p_independence_counting.loc_of_scaled_pair hXY.1 2) fun P hP => ⟨_, h_galois_bound _ le_rfl P hP⟩
  have h_scaling_3 : delta_i S ≤ 4 * delta_i S := by
    have : 0 ≤ delta_i S := by unfold delta_i; positivity
    linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * ∑ v, integrated_slice_measure v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * integrated_slice_measure v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_j_bound_2 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_smooth_number_bound
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ h_last_bound_4]
    have z_sub_x_ne_zero : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_sub_ne_zero : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.A.field_map P (l⁻¹.toNNReal • w₀))
      (w.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, integrated_slice_measure v P + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl fun P hP hQ => ?_
    have h := main_distance_bound.dist_bound_convolution w (h_weighted_homog_sum P hP).1 linear_le_tower h_chi_mul_2 extension_defect (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => integrated_slice_measure v P)
      (fun v => hfd v P hP _ (mod_p_independence_counting.mod_p_counting_bound hXY (hE P hP).1 (hE P hP).2.2 (degree_triple v) (hn3 v))) hQ
    linarith
  have hfin := w.main_counting_simplified hreg ht hyw h_sum_bound_26
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => h_galois_bound _ h_scaling_3 P hP) (g := fun P => ∑ v, integrated_slice_measure v P)
    (fun P => Finset.sum_nonneg fun v _ => rational_in_zmultiples_implies_zero v P) he independent_on_Z h_approx_bound_6
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end additive_combinatorics_sieve
