module

public import Proofs.iterated_sequence_build
public import Proofs.exponential_threshold_sequence_2
public import Proofs.galois_trace_indexing
public import Proofs.partition_fiber_structure
public import Proofs.weighted_sum_diophantine
public import Proofs.entropy_error_decay_bound
public import Proofs.threshold_annihilation_bound
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → quotient_valid_sections L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.galois_action_shift x = E.galois_action_shift y → x = y) →
      (∀ V, E.fiber_sum (sum_family f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.exponential_threshold_diophantine_approximation_main_10 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.multi_pair_truncation σ F)) ∧ E.closeness_condition m F (E.Z ^ k)⁻¹ (E.weighted_step_function (E.multi_pair_truncation σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q), is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
          (E.A : ℝ) * automorphism_family_weight m (E.weighted_step_function (E.multi_pair_truncation σ F)) + E.galois_averaged_triple_sum (sum_family f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
                norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) * norm_from_origin (E.weighted_sum_motive (σ (E.galois_action_shift (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.sieve_map_definition (E.mk_word (f a)) q X) (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation σ F)) q X)) := by
  intro κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := main_existence_result_diophantine_approximation_main_10 hH k
  obtain ⟨conditional_weight_function, hP⟩ := main_inequality_under_hypothesis hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := sum_beta_bound_under_injectivity hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := exists_threshold_annihilation_and_distance_bound (L := L)
  refine ⟨max (max nat_matrix_to_real conditional_weight_function) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm h_measurable_5 witt_map_eq hmn not_indep_x hbelow hdisj house_one_le_one_house_function_and_theta_polynomials bound_second bound_monotone_exponent h_frac_simplify hΛ
  classical
  have h : E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ :=
    ⟨hn, hnm, h_measurable_5, witt_map_eq, hmn, not_indep_x, hbelow, hdisj, house_one_le_one_house_function_and_theta_polynomials, bound_second, bound_monotone_exponent, h_frac_simplify, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.alg_closure_zmod_p_unitary_approximation_setup → E.galois_action_shift (τ, j) ∈ E.product_of_G := by
    intro τ j hj
    unfold product_of_G
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.product_of_G then E.build_sequence_diophantine_approximation_main_10 (sum_family f) V else 0
  have h_sigma_nonneg : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.product_of_G
    · simp only [σ', if_pos hV]
      exact modular_action_structure.support_function_variation.nonneg_partial_sum_weighted_bounds_2 (fun i _ => E.value_nonneg _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have h_sigma_prop : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.product_of_G
    · simp only [σ', if_pos hV]
      exact E.sum_bound_by_f_times_Lambda h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have h_log_height_bound : E.multi_pair_truncation σ' F = E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F := by
    funext τ j l
    unfold multi_pair_truncation
    by_cases h1 : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.product_of_G := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', h_sigma_nonneg, h_sigma_prop, h_log_height_bound ▸ hR'.1, h_log_height_bound ▸ hR'.2, ?_⟩
  intro q _ X hadm h_admissible_3 hq hX
  rw [h_log_height_bound]
  have h_sq_bound_2 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) * norm_from_origin (E.weighted_sum_motive (σ' (E.galois_action_shift (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) *
          norm_from_origin (E.weighted_sum_motive (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [h_sq_bound_2]
  set Θ := E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F with hΘ
  set n0 := E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function Θ) q X) with quadratic_form_real_part_nonnegativity
  have h_param_constraints_2 : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function Θ) q := ⟨le_trans hn hnm, hmn, witt_map_eq, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.weighted_step_function Θ) X h_param_constraints_2 hX
  have depth_bound_hypothesis : E.good_norm_condition m F q := E.double_F_counting_implies_F_counting h_admissible_3
  have ext_2 : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast h_measurable_5
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have aeval_gen_zero : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.sieve_map_definition (E.mk_word (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) ext_2
      (fun τ j => le_trans (not_indep_x a τ j) hnm) (house_one_le_one_house_function_and_theta_polynomials a)
      (fun V => le_trans (E.eigenvalue_count_monotone_in_multiplicity (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (bound_second V))
      (E.bounded_multiplicity_implies_counting (f a) (fun τ j => le_trans (not_indep_x a τ j) hnm) (le_trans hn hnm) hmn witt_map_eq hadm)
      depth_bound_hypothesis hX hvol hdist
  have h_finite_set_3 : ∀ a τ j, E.eta_times_n1_minus_one * ∑ l ∈ Finset.range (f a τ j),
        E.build_scaled_sequence (sum_family f) (E.galois_action_shift (τ, j)) (E.reverse_step_index j) l -
      (Real.sqrt E.N₁)⁻¹ * (norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) *
        norm_from_origin (E.weighted_sum_motive (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.regulator_vanishing_at_trivial, E.bilinear_form_zero_at_zero_diophantine_approximation_main_10, E.map_zero_is_zero_diophantine_approximation_main_10]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm h_admissible_3 hq hX
      rw [← mul_assoc]
      exact this
  have h_sum_bound_23 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) => h_finite_set_3 a τ j
  have h_sum_eq_3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => aeval_gen_zero a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at h_sum_bound_23 h_sum_eq_3
  have hreg := E.eigenvalue_sum_reindexing h (fun V k l => E.build_scaled_sequence (sum_family f) V k l)
  have hst := E.trace_inequality_bound_diophantine_approximation_main_10 (sum_family f) bound_second
  have top_val_eq := E.weighted_sum_identity_diophantine_approximation_main_10 σ' h_measurable_5 h_sigma_nonneg (fun V j => le_trans (h_sigma_prop V j) h_frac_simplify)
  rw [h_log_height_bound] at top_val_eq
  have top_val_exp_bound : ∑ V ∈ E.product_of_G, E.eta_times_n1_minus_one * ∑ j ∈ Finset.range F, σ' V j =
      E.eta_times_n1_minus_one * ∑ V ∈ E.product_of_G, ∑ j ∈ Finset.range F, E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [top_val_exp_bound] at top_val_eq
  obtain ⟨hc1, norm_inv_two_complex_le_one, h_last_bound_3, l_ne_one⟩ := E.cardinality_bounds_diophantine_approximation_main_10 (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have det_diophantine : ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) ≤ ∑ _V ∈ E.product_of_G, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast bound_second V
      _ = (E.product_of_G.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast h_measurable_5) witt_map_eq
          exact mul_le_mul norm_inv_two_complex_le_one h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have eval_rename_sum_inr_eq_aeval_map : E.eta_times_n1_minus_one * (E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have valuation_subring_integral : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ)) 3 (k + 1) hs0 det_diophantine
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) := by positivity
    calc E.eta_times_n1_minus_one * (E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right l_ne_one h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum (sum_family f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have bounded_rational_projection_from_linear_map : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have reduction_coordinate_height_dichotomy : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at h_sum_bound_23
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
