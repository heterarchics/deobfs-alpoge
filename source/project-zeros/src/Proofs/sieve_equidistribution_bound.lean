module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.projective_sieve_distance_bound
public import Proofs.approximation_bounds_transfer_2
public import Proofs.smooth_number_approx_bound
public import Proofs.approximation_construction_bounds
public import Proofs.arithmetic_closeness_bounds
public import Proofs.sieve_approximation_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def projective_point_mod_p_sieve_equidistribution (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def one_point_weighted_sum_sieve_equidistribution {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → option_int_type) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, option_int_type.mk_word (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • conditional_main_term P n (scaled_weight_family (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem main_equidistribution_bound_sieve_equidistribution {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_length_bound_2 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (g_le_t : (t : ℝ) ≤ sc.G) (R : ℕ) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → option_int_type)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, decreasing_truncated_sequence_prop sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (nonvanishing_log_representation : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.field_sieve_data sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, approximable_by_ball (approximation_data_field_sieve_construction.smul (c i) (indicator_map Q' (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i)))) (R / t) o) :
    normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T)
      (to_multilinear_map hν pt t R fun i => approximation_data_field_sieve_construction.smul (c i) (indicator_map Q' (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some (ν i))) (one_point_weighted_sum_sieve_equidistribution P sc.n ν nd t c ρ₀ g E)
          (projective_point_mod_p_sieve_equidistribution (P : ℕ) pt))
      (zmod_equidistribution_main.sieve_decay_power sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨w_lower_bound, h_ball_bound_3, -, -, -, -⟩ := approximation_bounds.chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have reduction_coordinate_height_dichotomy : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_coord_3 : ∀ i, matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (c i) (indicator_map Q' (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    approximation_bounds.smooth_number_approximation_bound eval2_homogeneous_scaling_compatible_embedding_lifting (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (nonvanishing_log_representation i) hnm
  have h_main_bound_3 := approximation_bounds.main_distance_bound_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting hν hk h_length_bound_2 existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity t htT g_le_t R h_smul_collinear hΛ _ ho h_coord_3 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have h_approx_cond_14 := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    main_sieve_estimate_sieve_equidistribution eval2_homogeneous_scaling_compatible_embedding_lifting (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (nonvanishing_log_representation i) hnm X hX
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => zmod_equidistribution_main.sieve_decay_power sc 5) _ h_approx_cond_14
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω cubic_diophantine_bound_for_helper_fn h_main_bound_3) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 :=
      mul_le_mul_of_nonneg_right h_length_bound_2 (Real.rpow_nonneg valuation_subring_integral.le _)
    linarith
  · rintro P - ⟨h4, hinj, h_hom_bound⟩ E hE apply_extension
    have h_y_in_ball : ∀ i, dist (w.A.field_map P ((indicator_map Q' (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i))).Y X))
        ((w.core P).core_morphism_map (conditional_main_term P sc.n (scaled_weight_family (ρ₀ i) (g i)) E (nd i))) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE apply_extension
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • conditional_main_term P sc.n (scaled_weight_family (ρ₀ i) (g i)) E (nd i) with hy
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v, one_point_weighted_sum_sieve_equidistribution P sc.n ν nd t c ρ₀ g E (option_int_type.mk_word (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, option_int_type.mk_word (P : ℕ) (some (ν i)) = option_int_type.mk_word (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [one_point_weighted_sum_sieve_equidistribution, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.field_map P ((approximation_data_field_sieve_construction.smul (c v) (indicator_map Q' (nd v) (ρ₀ v) (scaled_zmod_module (ρ₀ v) (J v)))).Y X))
        ((w.core P).core_morphism_map (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 := by
      intro v
      have h_s_c_ne_zero : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.field_map P (c v • (indicator_map Q' (nd v) (ρ₀ v) (scaled_zmod_module (ρ₀ v) (J v))).Y X))
        ((w.core P).core_morphism_map (c v • conditional_main_term P sc.n (scaled_weight_family (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, (w.core P).nnonneg_smul, normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul h_s_c_ne_zero (h_y_in_ball v) dist_nonneg (Real.rpow_nonneg valuation_subring_integral.le _)
    have hsum : ∑ v, dist (w.A.field_map P ((approximation_data_field_sieve_construction.smul (c v) (indicator_map Q' (nd v) (ρ₀ v) (scaled_zmod_module (ρ₀ v) (J v)))).Y X))
        ((w.core P).core_morphism_map (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have log_height_division_bound : 2 * (∑ v, dist (w.A.field_map P ((approximation_data_field_sieve_construction.smul (c v) (indicator_map Q' (nd v) (ρ₀ v) (scaled_zmod_module (ρ₀ v) (J v)))).Y X))
        ((w.core P).core_morphism_map (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5) := by
      rw [div_le_iff₀ transition_matrix_existence]
      linarith
    have t_lower_bound_6 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral htT
    have h_pow_le_pow_48 : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have eval_sum_result : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (h_hom_bound y _ one_point_weighted_sum_probabilistic_independence_bounds) ?_
    beta_reduce
    linarith

theorem approximation_to_limit {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_length_bound_2 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (g_le_t : (t : ℝ) ≤ sc.G) (R : ℕ) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → option_int_type)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, decreasing_truncated_sequence_prop sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (nonvanishing_log_representation : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.field_sieve_data sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (h_eq_image : o ≤ 1 / 100) (ho : ∀ i, approximable_by_ball (approximation_data_field_sieve_construction.smul (c i) (indicator_map (fun _ => q₀) (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, decreasing_truncated_sequence_prop sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.field_sieve_data sc q₀ (a' α)) (δ₀ : ℝ)
    (last_component_7 : sc.ω.weight_exception_sum_bound (1 / 8) fun P => ∀ E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some (ν i))) (one_point_weighted_sum_sieve_equidistribution P sc.n ν nd t c ρ₀ g E)
          (projective_point_mod_p_sieve_equidistribution (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • conditional_main_term P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    corner_distance_structure (to_multilinear_map hν pt t R fun i => approximation_data_field_sieve_construction.smul (c i) (indicator_map (fun _ => q₀) (nd i) (ρ₀ i) (scaled_zmod_module (ρ₀ i) (J i))))
      (approximation_data_field_sieve_construction.smul c' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (δ₀ + zmod_equidistribution_main.sieve_decay_power sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, h_iterate_growth, apply_bound_lemma, aw_sq_bound, pow_le_pow_base⟩ := approximation_bounds.chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have transition_matrix_existence : 0 < k := by omega
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, transition_matrix_existence⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_nonneg valuation_subring_integral.le _
  have reduction_coordinate_height_dichotomy : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.sc_T_lower_bound])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, transition_matrix_existence⟩ α := by
      have h1 := hQ ⟨0, transition_matrix_existence⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (nonvanishing_log_representation ⟨0, transition_matrix_existence⟩ α)
  have hS := main_equidistribution_bound_sieve_equidistribution (Q' := fun _ => q₀) eval2_homogeneous_scaling_compatible_embedding_lifting hν hk h_length_bound_2 existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity t htT g_le_t R h_smul_collinear hΛ nd hnd c ρ₀ hc hst hg
    hnm nonvanishing_log_representation J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := approximation_bounds.main_construction_bounds_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have h_coord_3 := fun i => approximation_bounds.smooth_number_approximation_bound (Q' := fun _ => q₀) eval2_homogeneous_scaling_compatible_embedding_lifting (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (nonvanishing_log_representation i) hnm
  have cone_element_from_finset := approximation_bounds.main_construction_bound_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting hν hk h_length_bound_2 existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity t htT g_le_t R h_smul_collinear _ ho h_coord_3
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tau_positive_2 valuation_subring_integral
  have h_tendsto_5 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_positive_2.le (by linarith [sc.sc_T_lower_bound])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    linarith
  have hε : zmod_equidistribution_main.sieve_decay_power sc 6 + 10 * o + zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 / 2 := by linarith
  have hN := approximation_bounds.closeness_of_approximations eval2_homogeneous_scaling_compatible_embedding_lifting hΛ hτ h_tendsto_5 hnm hq hlq cone_element_from_finset hTR hε hS hTS last_component_7
  refine (hN X hX).trans ?_
  have h_pow_le_pow_48 : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end spectral_character_approximation.sieve_equidistribution
