module

public import Proofs.weighted_smul_module
public import Proofs.cone_family_admissibility

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.core_map_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction
open entropy_decomposition_determinant.module_map_teichmuller katet_metric_space spectral_character_approximation.admissible_system_maps

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem dist_bound_under_core_map {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A))
    (P : Nat.Primes) (h_weighted_homog_sum : P ∈ sc.ω.S)
    (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable E)
    (h_eval_ne_prob : ∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).core_morphism_map (preserves_truncation X (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A)))
      ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v)) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  set t := conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v with ht
  set p := weighted_sum_module_element (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_rho_def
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
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneous_component_preserved_under_move : ∀ g' : equiv_relabeling_as_monodromy_matrix, loc_action g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, group_action_commutes_with_aggregate P sc.n h7 _ ha v hE g', dist_comm]
    refine (aggregate_map_lipschitz_bound P sc.n h7 _ ha h_kernel_cond v hE (hE.loc_action g')).trans ?_
    have hs := approximation_error_bound_admissible_system_maps eval2_homogeneous_scaling_compatible_embedding_lifting P h_weighted_homog_sum hnm X hX E hE h_eval_ne_prob g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := orbit_point_near_fixed_point X homogeneous_component_preserved_under_move
  obtain ⟨h_prime_contains, h_28⟩ := existence_of_approximate_fixed_point (w := w) P ρ₀ hA
  have h_vf_bound : preserves_truncation X (q ⊞₂ p) = q := by
    rw [op_commutativity, projection_ignores_independent_summand h_mul_le_16 (fun _ _ h => h) h_prime_contains h_28 hqX, iterated_step.fixed_point_implies_projection_identity hqX]
  have hd : dist (preserves_truncation X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (preserves_truncation X (t ⊞₂ p)) t ≤ dist (preserves_truncation X (t ⊞₂ p)) (preserves_truncation X (q ⊞₂ p)) + dist (preserves_truncation X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (weighted_triple_approximation.conditional_expectation_is_contraction (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [h_vf_bound]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (op_lipschitz _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).core_map_is_isometry.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.chain_edge_lengths_positive
  set u := sc.T ^ (1 / 1000 : ℝ) with h_u_exists_2
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have h_u_le_pow13 : u * u ≤ sc.T := by
    rw [h_u_exists_2, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have rho_u_le_rho_n : (ϱ : ℝ) ≤ u := by rw [h_rho_def]; push_cast; exact hρ
  have h1 := spectral_character_approximation.zmod_equidistribution_main.auxiliary_scalar_inequalities.T_e_product_bound_by_auxiliary eval2_homogeneous_scaling_compatible_embedding_lifting
  have h13 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have H_product_rule : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ rho_u_le_rho_n (by positivity) hu0).trans h_u_le_pow13
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have pow_k_eq_16 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have h_one_le_t_pow_2 : 0 ≤ sc.T * sc.e := by positivity
  have h_coeff_eq_5 : 1000 * (sc.T * sc.e) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end spectral_character_approximation.sieve_equidistribution.core_map_distance
