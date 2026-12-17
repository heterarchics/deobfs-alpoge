import Proofs.diophantine_approximation_estimates
import Proofs.sieve_approximation_composition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension normed_smul_metric_space
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p)

private theorem inverse_power_six_lower_bound {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ inverse_fifth_root t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [inverse_fifth_root, pow_succ, div_eq_mul_inv]
  gcongr

private theorem inverse_power_five_upper_bound {t : ℝ} (ht : 1 ≤ t) : inverse_fifth_root t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem main_implication_six_instance : main_implication_six := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide h_norm_bound_6 hj hz hzJ hε₁ hε₂ obtain_extra d_bound h₁ h₂
  have ok := wide.ok
  have implies_hecke_eigenvec_and_sl2_triple_3 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, lin_diff_eq⟩ := bounded_height_framework_2.schanuel_constants_2.diophantine_approximation_with_error_bound (n := n) hA h₀ 4 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in bounded_height_framework_2.schanuel_constants_2.good_filter, P s) → P s := fun h => bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 h s ok
  have lin_diff_eq := ev lin_diff_eq
  have vars_subset_s := ev (bounded_height_framework_2.schanuel_constants_2.eventually_inequality n (C₀ := 10) (by omega))
  have hloc := ev (bounded_height_framework_2.schanuel_constants_2.local_pair_decomposition n h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)))
  have implies_sieve_eventually := ev (bounded_height_framework_2.schanuel_constants_2.eventually_implies n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := 10) (by omega))
  obtain ⟨-, eventually_near_zero_2⟩ := ev bounded_height_framework_2.schanuel_constants_2.scaled_lo_bounded_by_lam
  have hti := ev (bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 8 6 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone
  have hκ := ev (bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 7 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (by omega))
  have param_ineq_result := ev (bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 2 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)))
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := ev bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J
  have h_schanuel_eventually := ev (bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 16 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lam_pow_a_le_J (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  have left_kernel_of_one_minus_eps : 16 ≤ s.J := h_schanuel_eventually.trans (main_result_with_hypotheses_padic_matrix_lie_algebra.trans h_compat_2)
  obtain ⟨hQ, -, nonvanishing_log_representation⟩ := exponential_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => T_at_one_equals_G _ j
  have zero : ∀ p, (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [bounded_computable_fn.galois_module_structure_galois_lattice_decomposition, metric_convex_combination]
  set k := exists_dyadic_partition (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 2 with hk
  have approximation_step_ten := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z / 2 + s.sc_log_nat_ceil_bound n 10) (by linarith) (by linarith) 0
  have sY := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z - Real.log (floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨antisymmetric_bilinear_form, hg, h_k_exists_2⟩ := vars_subset_s z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have exists_compatible_beta : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, exists_dyadic_partition, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (pair_index_to_nat k v) (by
    simpa [pair_index_to_nat] using (Nat.cast_le.2 v.2.le).trans exists_compatible_beta)
  choose E' h_k_exists_2 using h_k_exists_2
  choose E₁ E₂ bool_generator of_target hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j 1) ((𝒮 p).T.G j) _ _
    (floor_exp_half z) (E' p) (T_satisfies _ hj m₁) (zero p ▸ T_satisfies _ hj m₀) (T_le_W _ hj m₁) (zero p ▸ T_le_W _ hj m₀) approximation_step_ten.implies_loc sY.implies_loc
    (implies_sieve_eventually z _ (by linarith) antisymmetric_bilinear_form) (h_k_exists_2 p).1 (h_k_exists_2 p).2.1 (h_k_exists_2 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ approximation_step_ten
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, approximation_step_ten.implies_loc, sY.implies_loc, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    bool_generator, fun p v => approximate_decomposition (by linarith) (bool_generator p) (of_target p) (hg v)⟩
  obtain ⟨w, log_height_rational_bound, h_main_bound_3⟩ := fibre (Q := floor_exp_half z) U hA wide h_norm_bound_6 hj hQ (by linarith) hε₁ hε₂ obtain_extra d_bound
  have t1 : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have h_inv_pow6_lower := inverse_power_six_lower_bound t1
  have h_snd_bound := inverse_power_five_upper_bound t1
  have bounded_height_and_index_main_implication : (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 5 ≤ (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_inv_bound_3 : 8 * s.sc_inv_lam_pow_c 1 ≤ inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := hti.trans h_inv_pow6_lower
  have group_action_jet_smoothness : ratio_mod_p s * Real.log (floor_exp_half z) ≤ s.lam * s.J :=
    mul_le_mul eventually_near_zero_2 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_pos_inv_lam_pow := pos 1
  have hfin := lin_diff_eq 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) _ _ w _ hj m₁ (by linarith) antisymmetric_bilinear_form log_height_rational_bound ?_ h_main_bound_3 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine bounded_height_framework_2.schanuel_constants_2.approximation_monotone_in_parameters_sieve_approximation_bounds_2 hfin le_rfl ?_
    have := power_sum_bound_sieve_approximation_bounds_2_2 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using param_ineq_result
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : scaled_lambda s 5 = (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 5 := rfl
    linarith

end bounded_height_framework_2.E.main_result_estimates
