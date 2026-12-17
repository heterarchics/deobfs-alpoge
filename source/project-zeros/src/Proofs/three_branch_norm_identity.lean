module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_bound
public import Proofs.gaussian_factor_invariance
public import Proofs.divided_difference_bound
public import Proofs.cone_eval_mod_p
public import Proofs.monotone_approximability_radius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.three_branch_norm_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

def three_branch_nnnorm_family (g : Parameters) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => truncated_weighted_sum_above_index g f r m α) fun _ => fun α => truncated_weighted_sum_by_index g f r k α

theorem three_branch_family_index_zero (g : Parameters) (f : ℕ → ℕ) (r m k : ℕ) :
    three_branch_nnnorm_family g f r m k 0 = fun α => truncated_weighted_sum_above_index g f r m α := rfl

theorem three_branch_family_index_one (g : Parameters) (f : ℕ → ℕ) (r m k : ℕ) :
    three_branch_nnnorm_family g f r m k 1 = fun α => truncated_weighted_sum_by_index g f r k α := rfl

theorem three_branch_family_index_two (g : Parameters) (f : ℕ → ℕ) (r m k : ℕ) :
    three_branch_nnnorm_family g f r m k 2 = fun α => truncated_weighted_sum_by_index g f r k α := rfl

theorem zmod_inj_of_lt_three_branch_norm_bounds {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem scalar_mul_preserves_property_three_branch_norm_bounds {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem main_identity_three_branch {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {g : Parameters} {f : ℕ → ℕ} {n r m k : ℕ} (main_conjunction_third_group_holds : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_aeval_in_p_2 : r < (P : ℕ))
    (h_bdd_support : truncation_cone_approximation.bounded_support_function (P : ℕ) n ϖ (weighted_sum_over_partition g f)) (h_gamma_bound_3 : ∀ j μ, weighted_indicator_sum_sieve_approximation_2 g f j μ = truncation_cone_approximation.of_submodule (weighted_sum_over_partition g f) j μ)
    (hst : ∀ i α, decreasing_truncated_sequence_prop n (three_branch_nnnorm_family g f r m k i α))
    (E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable E) :
    build_W_prime_M_F_from_E n ϖ m k g f P (restrict_fin_range k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
                             fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
                               (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i)) 0 (three_branch_nnnorm_family g f r m k) E)
                               (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold build_W_prime_M_F_from_E
  rw [dif_pos h7]
  have hsub := truncation_cone_approximation.divided_difference_height_bound (w.sys P h7) w.rational_linear_map_integrality h_aeval_in_p_2 hn h_bdd_support main_conjunction_third_group_holds one_point_weighted_sum_probabilistic_independence_bounds (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => restrict_fin_range k m E o ((), i)) = fun ω => truncation_cone_approximation.comp_2 r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_zero_locus_prop : (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, option_int_type.mk_word, eq_comm]
  have existence_special_eigenvector : sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution]
  have hn3 : truncation_cone_approximation.three_point_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold truncation_cone_approximation.three_point_finset
    simp [option_int_type.mk_word]
  have h0 : option_int_type.mk_word (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [option_int_type.mk_word]
  have hch : ∀ j u : Fin 3, option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [option_int_type.mk_word, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := zmod_inj_of_lt_three_branch_norm_bounds (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have almost_every : ∀ u : Fin 3, sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i)) 0
      (three_branch_nnnorm_family g f r m k) E (option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * mk_renaming_perm (example_values u)) • cone_family_by_option_int (w.sys P h7) n (sieve_equidistribution.scaled_weight_family 0 (three_branch_nnnorm_family g f r m k u) ()) Z (example_values u) := by
    intro u
    have hex : ∃ i, option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold sieve_equidistribution.conditional_main_term
    rw [dif_pos h7, Finset.univ_unique, finprod_singleton]
  have local_factor_prop : ∀ u : Fin 3, u ≠ 0 → ((ϖ * mk_renaming_perm (example_values u)) • sieve_equidistribution.scaled_weight_family (r := r) 0 (three_branch_nnnorm_family g f r m k u) () :
      mono_data r) = truncation_cone_approximation.index_shift_operator r k (ϖ • truncation_cone_approximation.scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) (weighted_sum_over_partition g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : three_branch_nnnorm_family g f r m k u = fun α => truncated_weighted_sum_by_index g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : mk_renaming_perm (example_values u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncated_weighted_sum_by_index, if_pos hik, truncation_cone_approximation.index_shift_operator, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncated_weighted_sum_by_index, if_neg hik, truncation_cone_approximation.index_shift_operator, dif_pos h1,
          truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, h_gamma_bound_3, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have h_nonneg_11 : ((ϖ * mk_renaming_perm (example_values 0)) • sieve_equidistribution.scaled_weight_family (r := r) 0 (three_branch_nnnorm_family g f r m k 0) () : mono_data r) =
      ϖ • truncation_cone_approximation.scaled_indicator_tuple (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (weighted_sum_over_partition g f) := by
    funext i j μ
    simp only [three_branch_family_index_zero]
    by_cases hasFDeriv_im_of_hasDerivAt : (i : ℕ) ≤ m
    · simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncated_weighted_sum_above_index, if_neg (not_lt.mpr hasFDeriv_im_of_hasDerivAt), if_pos hasFDeriv_im_of_hasDerivAt,
        truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, h_gamma_bound_3, add_zero, mk_renaming_perm, example_values]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncated_weighted_sum_above_index, if_pos hmi, if_neg hasFDeriv_im_of_hasDerivAt,
        truncation_cone_approximation.scaled_indicator_tuple, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, all_satisfy_predicate n (sieve_equidistribution.scaled_weight_family (r := r) 0 (three_branch_nnnorm_family g f r m k u) ()) :=
    fun u i => scalar_mul_preserves_property_three_branch_norm_bounds (hst u ((), i)) _
  have h_m_le_12 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_zero_locus_prop, existence_special_eigenvector, sieve_equidistribution.specific_point_invariance (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [option_int_type.mk_word], almost_every 2, ← linear_in_first_arg (w.sys P h7) (hT 2) _ one_point_weighted_sum_probabilistic_independence_bounds, local_factor_prop 2 (by decide)]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word, h_m_le_12]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [option_int_type.mk_word], almost_every 1, ← linear_in_first_arg (w.sys P h7) (hT 1) _ one_point_weighted_sum_probabilistic_independence_bounds, local_factor_prop 1 (by decide)]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [option_int_type.mk_word], almost_every 0, ← linear_in_first_arg (w.sys P h7) (hT 0) _ one_point_weighted_sum_probabilistic_independence_bounds, h_nonneg_11]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word]
    rfl


theorem cube_root_bound_from_3000th_power {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem sequence_ratio_bound (sc : sieve_parameter_context) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 2 := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 5 = zmod_equidistribution_main.sieve_decay_power sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    congr 1
    ring
  have h_det_norm_lower_bound : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have reduction_coordinate_height_dichotomy : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ reduction_coordinate_height_dichotomy
  exact inv_anti₀ (by norm_num) h_det_norm_lower_bound

theorem linear_bound_from_3000th_power {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := cube_root_bound_from_3000th_power (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem partition_sets_disjoint_three_branch_norm_bounds (g : Parameters) {i j : ℕ} (h : i ≠ j) : Disjoint (g.pairing_map i) (g.pairing_map j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [Parameters.pairing_map, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.beta_pos_x.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.h_eta_pos_4.le
  linarith [h1.2, h2.1]

theorem selector_at_matching_index (g : Parameters) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.pairing_map i₀) : weighted_sum_over_partition g f μ = f i₀ := by
  classical
  unfold weighted_sum_over_partition
  rw [Finset.sum_eq_single i₀ (fun i _ kernel_nonzero_2 => by
      have hni : μ ∉ g.pairing_map i := fun h => Set.disjoint_left.mp (partition_sets_disjoint_three_branch_norm_bounds g kernel_nonzero_2) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem selector_outside_partition (g : Parameters) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.pairing_map i) :
    weighted_sum_over_partition g f μ = 0 := by
  classical
  unfold weighted_sum_over_partition
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem step_function_eq_selector_apply (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    weighted_indicator_sum_sieve_approximation_2 g f j μ = truncation_cone_approximation.of_submodule (weighted_sum_over_partition g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.pairing_map i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [truncation_cone_approximation.of_submodule, selector_at_matching_index g f hi₀ hμ]
    unfold weighted_indicator_sum_sieve_approximation_2
    rw [Finset.sum_eq_single i₀ (fun i _ kernel_nonzero_2 => by
        have hni : μ ∉ g.pairing_map i := fun h => Set.disjoint_left.mp (partition_sets_disjoint_three_branch_norm_bounds g kernel_nonzero_2) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [truncation_cone_approximation.of_submodule, selector_outside_partition g f h]
    unfold weighted_indicator_sum_sieve_approximation_2
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem selector_bounded (g : Parameters) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    weighted_sum_over_partition g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.pairing_map i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [selector_at_matching_index g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [selector_outside_partition g f h]
    exact Nat.zero_le _

theorem step_function_bounded_three_branch_norm_bounds (g : Parameters) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : decreasing_truncated_sequence_prop N (weighted_indicator_sum_sieve_approximation_2 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [step_function_eq_selector_apply]
    unfold truncation_cone_approximation.of_submodule
    split_ifs <;> simp
  · rw [step_function_eq_selector_apply, step_function_eq_selector_apply]
    unfold truncation_cone_approximation.of_submodule
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [step_function_eq_selector_apply]
    unfold truncation_cone_approximation.of_submodule
    have := selector_bounded g f hf μ
    simp [show ¬ j < weighted_sum_over_partition g f μ by omega]

theorem helper_is_zero_or_step_function (g : Parameters) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    three_branch_nnnorm_family g f r m k i α = 0 ∨ three_branch_nnnorm_family g f r m k i α = weighted_indicator_sum_sieve_approximation_2 g f := by
  fin_cases i
  · show truncated_weighted_sum_above_index g f r m α = 0 ∨ truncated_weighted_sum_above_index g f r m α = weighted_indicator_sum_sieve_approximation_2 g f
    unfold truncated_weighted_sum_above_index
    split_ifs <;> simp
  · show truncated_weighted_sum_by_index g f r k α = 0 ∨ truncated_weighted_sum_by_index g f r k α = weighted_indicator_sum_sieve_approximation_2 g f
    unfold truncated_weighted_sum_by_index
    split_ifs <;> simp
  · show truncated_weighted_sum_by_index g f r k α = 0 ∨ truncated_weighted_sum_by_index g f r k α = weighted_indicator_sum_sieve_approximation_2 g f
    unfold truncated_weighted_sum_by_index
    split_ifs <;> simp

end spectral_character_approximation.three_branch_norm_bounds
