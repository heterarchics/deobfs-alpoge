module

public import Proofs.weighted_smul_module
public import Proofs.cone_family_admissibility

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.norm_and_entropy_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction
open entropy_decomposition_determinant.module_map_teichmuller katet_metric_space spectral_character_approximation.admissible_system_maps

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem norm_triangle_inequality_norm_and_entropy_estimates {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := norm_sq_expansion x y
  have hi := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  have h2 : norm_from_origin (x ⊞₂ y) ^ 2 ≤ (norm_from_origin x + norm_from_origin y) ^ 2 := by
    rw [h]; nlinarith [norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity [norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]) two_ne_zero).1 h2

private theorem norm_finset_sum_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (norm_triangle_inequality_norm_and_entropy_estimates _ _).trans (add_le_add le_rfl ih)

private theorem entropy_log_bound_norm_and_entropy_estimates {A : product_finite_type → ∀ α, ZMod (Q α)} (hA : uniform_random_variable A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [uniform_random_variable.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem main_estimate_triple_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A))
    (P : Nat.Primes) (h_weighted_homog_sum : P ∈ sc.ω.S)
    (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable E)
    (h_eval_ne_prob : ∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    norm_from_origin (conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      norm_from_origin (weighted_sum_module_element (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(zmod_equidistribution_main.sieve_decay_power sc 3 * norm_from_origin (weighted_sum_module_element (w := w) P ρ₀ A)) ≤
        inner_product_form (conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v) (weighted_sum_module_element (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  set t := conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v with ht
  set p := weighted_sum_module_element (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_rho_def
  set u := sc.T ^ (1 / 1000 : ℝ) with h_u_exists_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := zero_le_one.trans analytic_approx
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have h_u_le_pow13 : u * u ≤ sc.T := by
    rw [h_u_exists_2, ← Real.rpow_add (zero_lt_one.trans_le analytic_approx)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have rho_u_le_rho_n : (ϱ : ℝ) ≤ u := by rw [h_rho_def]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : uniform_random_variable A := independent_family_measure.pair_independent_snd h_analytic_2
  have hX : Loc X := h_analytic_2.1.comp Prod.fst
  have h_mul_le_16 : Indep A X := (uniform_random_variable.indep_2 h_analytic_2).symm
  have ha : ∀ φ, all_satisfy_predicate sc.n (scaled_weighted_family ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_kernel_cond : ∀ φ i, ∀ μ ∈ open_interval_one_to_p (P : ℕ), scaled_weighted_family ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have h_log_height_bound_2 : H A ≤ u * u :=
    (entropy_log_bound_norm_and_entropy_estimates hA nonvanishing_log_representation).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have h_kernel_bound_2 : ∀ {Γ : Type} (Z : product_finite_type → Γ), Loc Z → measurable_wrt Z A → norm_from_origin (kernel_quotient_path_construction (w.core P).W' Z) ≤ u := by
    intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds center_support_prop
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((entropy_deterministic_map hA.1 center_support_prop).trans h_log_height_bound_2)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : norm_from_origin p ≤ u ^ 2 := by
    rw [hp]
    unfold weighted_sum_module_element
    refine (norm_triangle_inequality_norm_and_entropy_estimates _ _).trans ?_
    rw [norm_smul_nnreal]
    have h1 : norm_from_origin (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o)) ≤ r * u := by
      refine (norm_finset_sum_bound _ _).trans ?_
      calc ∑ i ∈ Finset.range r, norm_from_origin (kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => h_kernel_bound_2 _ (hA.1.comp (restrict_zmod_family i)) (fun o o' h => congrArg (restrict_zmod_family i) h)
        _ = r * u := by simp
    have h2 := h_kernel_bound_2 A hA.1 (fun o o' h => h)
    calc norm_from_origin (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o)) +
          ρ₀ * norm_from_origin (kernel_quotient_path_construction (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have log_witness_bound : (sc.n : ℝ) * Real.log P ≤ u := by
    have h_diag := (sc.scaled_component_has P h_weighted_homog_sum).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := eval2_homogeneous_scaling_compatible_embedding_lifting.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ φ, norm_from_origin (cone_family_by_option_int (w.sys P h7) sc.n (scaled_weighted_family ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have one_point_weighted_sum_probabilistic_independence_bounds := slice_preserves_admissibility P sc.n hE φ
    cases v with
    | none =>
      refine (additive_combinatorics_sieve.Cone.cone_norm_bound (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => h_kernel_cond φ (Fin.rev i) μ hμ) one_point_weighted_sum_probabilistic_independence_bounds).trans ?_
      gcongr
    | some z =>
      refine (additive_combinatorics_sieve.Cone.cone_norm_bound (w.sys P h7) (ha φ) (h_kernel_cond φ) (elementary_map_preserves_property P sc.n one_point_weighted_sum_probabilistic_independence_bounds z)).trans ?_
      gcongr
  have alternative_bound_from_bundle_holds : norm_from_origin t ≤ u ^ 3 := by
    rw [ht]
    unfold conditional_system_evaluation
    simp only [h7, ↓reduceDIte]
    refine (norm_finset_sum_bound _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => house_one_le_one_house_function_and_theta_polynomials φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneous_component_preserved_under_move : ∀ g' : equiv_relabeling_as_monodromy_matrix, loc_action g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, group_action_commutes_with_aggregate P sc.n h7 _ ha v hE g', dist_comm]
    refine (aggregate_map_lipschitz_bound P sc.n h7 _ ha h_kernel_cond v hE (hE.loc_action g')).trans ?_
    have hs := approximation_error_bound_admissible_system_maps eval2_homogeneous_scaling_compatible_embedding_lifting P h_weighted_homog_sum hnm X hX E hE h_eval_ne_prob g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := orbit_point_near_fixed_point X homogeneous_component_preserved_under_move
  have hqp : 0 ≤ inner_product_form q p := by
    rw [hp]
    unfold weighted_sum_module_element
    refine le_trans ?_ (additive_pairing q _ _)
    have h1 : ∀ i, inner_product_form q (kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o)) = 0 := fun i =>
      (indep_conditional_expectation_orthogonality (h_mul_le_16.symm.mono (fun o o' h => h) (fun o o' h => congrArg (restrict_zmod_family i) h)) hqX).2
    have h2 : inner_product_form q (kernel_quotient_path_construction (w.core P).W' A) = 0 := (indep_conditional_expectation_orthogonality h_mul_le_16.symm hqX).2
    have h3 := pairing_finset_sum q (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [inner_smul_right_normed_cone_structure, h2, mul_zero]
    linarith
  have h_eta_cont_diff : η ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    have he := sc.chain_edge_lengths_positive
    have H_product_rule : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ rho_u_le_rho_n (by positivity) hu0).trans h_u_le_pow13
    have h1 := spectral_character_approximation.zmod_equidistribution_main.auxiliary_scalar_inequalities.T_e_product_bound_by_auxiliary eval2_homogeneous_scaling_compatible_embedding_lifting
    have h13 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have z_sub_x_ne_zero : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [z_sub_x_ne_zero]
    have h_m_bound_3 : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have h_one_le_t_pow_2 : 0 ≤ sc.T * sc.e := by positivity
    have h_coeff_eq_5 : 1000 * (sc.T * sc.e) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by rw [dist_comm]; exact hqt.trans h_eta_cont_diff
  refine ⟨alternative_bound_from_bundle_holds.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (cross_inner_product_approx p t q)).1
  rw [inner_symm_normed_cone_structure p q] at hd
  rw [inner_symm_normed_cone_structure t p]
  have hpn0 := norm_nonneg_normed_cone_structure_3 p
  nlinarith

end spectral_character_approximation.sieve_equidistribution.norm_and_entropy_estimates
