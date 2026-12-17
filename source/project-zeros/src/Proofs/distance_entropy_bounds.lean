module

public import Proofs.filter_moment_lower_bound
public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_lift_constructions
public import Proofs.orthogonal_cone_family
public import Proofs.cone_family_admissibility
public import Proofs.cone_set_integrability
public import Proofs.step_function_approximation_2
public import Proofs.entropy_sieve_bound
public import Proofs.backward_recurrence
public import Proofs.sum_map_equivariance
public import Proofs.entropy_dependence_restriction
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.approximation_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace distance_measure_entropy_bounds

theorem foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_distance_triangle_inequality {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (s : Finset σ) (u v : σ → X) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity u v s.toList

theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x A ≤ entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x B := by
  unfold entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x
  exact measureReal_mono (fun o ho => h o ho)

theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => A o ∨ B o) ≤ entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x A + entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x B := by
  unfold entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem indicator_function_bound {r n : ℕ} {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    all_satisfy_predicate n (t • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [spectral_character_approximation.orthogonal_cone_family.cone_component_formula]
  refine additive_combinatorics_sieve.step_function_approximation.scalar_mul_preserves_bound (additive_combinatorics_sieve.Cone.cone_unit_satisfies (measurable_const.indicator jacket_instance) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem entropy_bound_nearby_functions {l N : ℕ} [NeZero N] {Z₁ Z₂ : product_finite_type → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => Z₁ o ≠ Z₂ o) ≤ q) (norm_inv_two_rat_le_one : q ≤ 1 / 2) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.shifted_pair h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := entropy_decomposition_determinant.probabilistic_independence_bounds.entropy_bound_by_cardinality hL 0
  have hp : entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => Z₁ o - Z₂ o ≠ 0) = entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => Z₁ o ≠ Z₂ o) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.probability_congr fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => Z₁ o ≠ Z₂ o) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.nonneg_modular_update_probability _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have nonvanishing_log_representation : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have h_binomial_expansion : Real.binEntropy (entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (additive_combinatorics_sieve.binary_entropy_sqrt_bound hp0 (hq.trans norm_inv_two_rat_le_one)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add h_binomial_expansion (mul_le_mul_of_nonneg_right hq nonvanishing_log_representation))

theorem vector_disagreement_bound {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : is_norm_on_R2 κ m → product_finite_type → ZMod N}
    (h₁ : ∀ α, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := filter_measure_monotone_filter_measure_lattice himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      additive_combinatorics_sieve.outer_measure_subadditivity_finite_independence_outer_measure _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end distance_measure_entropy_bounds

theorem main_approximation_bound_approximation_distance_bounds_2_2 : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → zmod_equidistribution_main.sieve_condition sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : is_norm_on_R2 κ m → product_finite_type → ℤ) (E₁ E₂ : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ m)), valid_modular_assignment τ₁ E₁ V → valid_modular_assignment τ₂ E₂ V →
      dist (ϖ⁻¹ • filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          zmod_equidistribution_main.sieve_decay_power sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ intro_hypothesis_8 h_scaled_bound_le_threshold eval2_homogeneous_scaling_compatible_embedding_lifting κ m _hm h_m_le_theta kappa_le_theta P h7 mul_le_mul_right_3 ϖ hϖ 𝒥 jacket_instance τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ h_approx_condition h_prob_indep_bound_5
  obtain ⟨h_t_lower_bound, -, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_t_lower_bound
  clear h_t_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have theta_le_sc : Θ ≤ sc.T := by simpa using h_scaled_bound_le_threshold
  have h_applied_8 : (m : ℝ) ≤ sc.T := h_m_le_theta.trans theta_le_sc
  have h_tower_bound_2 : (κ : ℝ) ≤ sc.T := kappa_le_theta.trans theta_le_sc
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have log_witness_bound : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_log_norm_bound : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := mul_le_mul_right_3.trans hrp
  have h_sum_bound_3 : sc.T⁻¹ ≤ spectral_character_approximation.zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold spectral_character_approximation.zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr valuation_subring_integral
  have h_mem_filter : sc.T * u = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (distance_measure_entropy_bounds.vector_disagreement_bound h_approx_condition.2 h_prob_indep_bound_5.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * h_mem_filter
  have hH : ∀ k : Fin κ,
      √(entropy_decomposition_determinant.probabilistic_independence_bounds.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := spectral_character_approximation.admissible_system_maps.slice_preserves_admissibility P m h_approx_condition.1 k
    have hU₂ := spectral_character_approximation.admissible_system_maps.slice_preserves_admissibility P m h_prob_indep_bound_5.1 k
    have iterate_monotone_x : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := distance_measure_entropy_bounds.entropy_bound_nearby_functions hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h_log_norm_bound (mul_nonneg (Nat.cast_nonneg _) log_witness_bound)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * h_mem_filter
    have u_pow_ineq : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have pow_77_le_pow_39 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have l_maps_to_zero := h1.trans (add_le_add le_rfl h2)
    have h_bound_110 : entropy_decomposition_determinant.probabilistic_independence_bounds.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine l_maps_to_zero.trans ?_
      linarith [s1, u_pow_ineq, pow_77_le_pow_39, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt h_bound_110
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ v : Fin 3, spectral_character_approximation.Filter.complement_weight v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [spectral_character_approximation.Filter.complement_weight, spectral_character_approximation.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (spectral_character_approximation.Filter.complement_weight v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (implies_hecke_eigenvec_and_sl2_triple_3 v))
  have h_kernel_cond : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • decreasing_scalar_cone_sequence m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : additive_combinatorics_sieve.Cone.truncate_at_j m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
      split_ifs
      · exact hγ
      · simp
    rw [spectral_character_approximation.orthogonal_cone_family.cone_component_formula]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • additive_combinatorics_sieve.Cone.truncate_at_j m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * additive_combinatorics_sieve.Cone.truncate_at_j m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have h_scaled_bound_8 : ((spectral_character_approximation.Filter.three_point_set_sieve_constructions (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (spectral_character_approximation.Filter.three_point_set_sieve_constructions (P : ℕ)).card ≤ 3 := by
      classical
      unfold spectral_character_approximation.Filter.three_point_set_sieve_constructions
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold filter_construction_sieve_constructions_3
    refine (dense_module_embedding.sum_map_lipschitz _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (distance_measure_entropy_bounds.finset_sum_distance_triangle_inequality _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (spectral_character_approximation.admissible_system_maps.system_map_lipschitz_bound P h7 m (distance_measure_entropy_bounds.indicator_function_bound jacket_instance le_rfl _)
          (fun i μ _ => h_kernel_cond _ (ht _) i μ) _ (spectral_character_approximation.admissible_system_maps.slice_preserves_admissibility P m h_approx_condition.1 k)
          (spectral_character_approximation.admissible_system_maps.slice_preserves_admissibility P m h_prob_indep_bound_5.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h_scaled_bound_8 hc
  have h_varpi_ne_zero : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have complex_sign_to_zmod2 : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ h_varpi_ne_zero, one_mul]
  have nonlattice_tuple_shift : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have final_assembly_result : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul h_tower_bound_2 h_applied_8 (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * h_mem_filter
  have h_minkowski_growth : 60 * u ^ 17 ≤ u / 2 := by
    have pow_k_eq_16 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow_k_eq_16 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := complex_sign_to_zmod2
    _ ≤ 60 * u ^ 17 := nonlattice_tuple_shift
    _ ≤ u / 2 := h_minkowski_growth
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 4 / 2 := by linarith

end spectral_character_approximation.Filter.approximation_distance_bounds
